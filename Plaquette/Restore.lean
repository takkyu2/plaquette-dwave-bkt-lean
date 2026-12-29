module

public import Plaquette.RawD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Undo the local representation for the equal-time pair.
The two-point denominator is always the full electronic partition function. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
open scoped Matrix.Norms.L2Operator
namespace Crystal
open Tensor Local Plaquette.Lattice Mirror
set_option synthInstance.maxSize 4096


variable {n d M : ℕ}


open Net
section
variable {κ : Type} [Fintype κ]

def cellAvg (A : Fin 64 → Sq κ) := (1/64:ℝ) • ∑ i, A i

theorem bilinear_avg (μ : Sq κ →ₗ[ℝ] ℝ) (A B : Fin 64 → Sq κ) :
    μ (cellAvg A * cellAvg B) = (1/4096:ℝ) * ∑ i, ∑ j, μ (A i * B j) := by
  rw [cellAvg,cellAvg,Matrix.smul_mul,Matrix.mul_smul,Matrix.sum_mul]
  simp only [Matrix.mul_sum,map_smul,map_sum,smul_eq_mul]
  ring

omit [Fintype κ] in
theorem cellAvg_tr (A : Fin 64 → Sq κ) : (cellAvg A)ᵀ = cellAvg (fun i => (A i)ᵀ) := by
  rw [cellAvg,cellAvg,transpose_smul,transpose_sum]

theorem restore_sum (μ : Sq κ →ₗ[ℝ] ℝ) (A B C D : Fin 64 → Sq κ) (h : ∀ i j,
    weightD * μ (A i * B j) - (0.000001 + if i=j then 0.059 else 0) ≤ μ (C i * D j)) :
    weightD * μ (cellAvg A * cellAvg B) - 0.001 ≤ μ (cellAvg C * cellAvg D) := by
  have hh := sum_le_sum (s := univ) (fun i _ => sum_le_sum (s := univ) (fun j _ => h i j))
  simp only [sum_sub_distrib,← Finset.mul_sum,sum_add_distrib,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,sum_ite_eq,mem_univ,ite_true,Nat.cast_ofNat] at hh
  rw [bilinear_avg,bilinear_avg]
  linarith only [hh]

end

variable (hd : 0 < d) (hn : 64 + 2*n ≤ 70) {g β : ℝ}

theorem physical_D (x : Grid n d) (a : Fin 64) :
    (network hd hn).raw (x,a) = pair x a :=
  install_pair (modesOf (x,a)) (negative x)

theorem physical_mean (x : Grid n d) :
    cellAvg (fun i => (network hd hn).raw (x,i)) = totalPair 64 x := by
  simp only [cellAvg,physical_D,totalPair,one_div,Nat.cast_ofNat]

def dCorr (g β : ℝ) (x y : Grid n d) : ℝ :=
  distribution n d 64 g β (totalPair 64 x * (totalPair 64 y)ᵀ)

def transverseCorr (g β : ℝ) (x y : Grid n d) : ℝ :=
  distribution n d 64 g β (moment x * moment y)

include hd hn in
theorem restore (hg : 0 < g) (hi : g ≤ 10^(-18:ℤ)) (hb : 0 < β)
    (hc : 1/200 ≤ β*g^2) (x y : Grid n d) :
    weightD * transverseCorr g β x y - 0.001 ≤ dCorr g β x y := by
  let G := network hd hn
  have ht : ∀ i j : Fin 64, weightD * G.avg g β (G.east (x,i) * G.east (y,j)) -
      (0.000001 + if i=j then 0.059 else 0) ≤ G.avg g β (G.raw (x,i) * (G.raw (y,j))ᵀ) := by
    intro i j
    refine le_trans ?_ (G.completed (G.cold hg.le hb hc) hg.le hi (x,i) (y,j))
    apply sub_le_sub_left
    apply add_le_add le_rfl
    by_cases h : i = j <;> simp [h]
    split <;> norm_num
  rw [transverseCorr,dCorr,← physical_mean hd hn,← physical_mean hd hn,cellAvg_tr,← actual hd hn]
  exact restore_sum (G.avg g β) (fun i => G.east (x,i)) (fun j => G.east (y,j))
    (fun i => G.raw (x,i)) (fun j => (G.raw (y,j))ᵀ) ht

include hd hn in
theorem within_cell_pair (hg : 0 < g) (hi : g ≤ 10^(-18:ℤ)) (hb : 0 < β)
    (hc : 1 ≤ β*g^2) :
    0.016 * volume n d ≤ ∑ x : Grid n d, dCorr g β x x := by
  have hv := transverse_bound hd hn hg hi hb hc
  have hh := sum_le_sum (s := univ) (fun x _ =>
    restore hd hn hg hi hb (by linarith only [hc]) x x)
  rw [sum_sub_distrib,← Finset.mul_sum,sum_const,card_univ,nsmul_eq_mul] at hh
  change weightD * strengths n d g β - volume n d * 0.001 ≤ _ at hh
  refine le_trans ?_ hh
  have ht := mul_le_mul weight_range.1.le hv
    (mul_nonneg (by norm_num) (volume_pos n d).le) (by linarith only [weight_range.1])
  linarith only [ht,volume_pos n d]

end Crystal
end Plaquette
