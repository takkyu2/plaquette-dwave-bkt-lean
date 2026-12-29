module

public import Plaquette.Restore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Uniform two-point estimate away from the diagonal. -/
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

theorem add_up {A B : Fin 64 → Fin 64 → ℝ} {k r : ℝ}
    (h : ∀ i j, |A i j - k * B i j| ≤ r) :
    |(1/4096:ℝ) * (∑ i, ∑ j, A i j) - k * ((1/4096:ℝ) * ∑ i, ∑ j, B i j)| ≤ r := by
  have he := sum_le_sum (s := univ) (fun i _ => (abs_sum_le_sum_abs _ _).trans
    (sum_le_sum (s := univ) fun j _ => h i j))
  have ht := (abs_sum_le_sum_abs _ _).trans he
  simp only [sum_sub_distrib,← Finset.mul_sum,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_ofNat] at ht
  rw [abs_le] at ht ⊢
  constructor <;> linarith only [ht.1,ht.2]

variable (hd : 0 < d) (hn : 64 + 2*n ≤ 70) {g β : ℝ}

include hd hn in
theorem transfer (hg : 0 ≤ g) (hb : 0 < β) (hc : 1/200 ≤ β*g^2)
    {x y : Grid n d} (h : x ≠ y) :
    |dCorr g β x y - weightD * transverseCorr g β x y| ≤ 800000*g := by
  let G := network hd hn
  rw [dCorr,transverseCorr,← physical_mean hd hn,← physical_mean hd hn,cellAvg_tr,
    ← actual hd hn]
  change |G.avg g β (cellAvg _ * cellAvg _) - weightD *
    G.avg g β (cellAvg (fun i => G.east (x,i)) * cellAvg (fun j => G.east (y,j)))| ≤ _
  rw [bilinear_avg,bilinear_avg]
  exact add_up fun i j => G.off_diagonal (G.cold hg hb hc) hg
    (show (x,i) ≠ (y,j) from fun he => h (congrArg Prod.fst he))

def distinctCorr (g β : ℝ) (x : Grid n d) := (1/4096:ℝ) *
  ∑ i : Fin 64, ∑ j : Fin 64, if i = j then 0 else
    distribution n d 64 g β (pair x i * (pair x j)ᵀ)

include hd hn in
theorem distinct_cell (hg : 0 < g) (hi : g ≤ 10^(-18:ℤ)) (hb : 0 < β)
    (hc : 1/200 ≤ β*g^2) (x : Grid n d) :
    weightD * transverseCorr g β x x - 0.001 ≤ distinctCorr g β x := by
  let G := network hd hn
  have hh (i j : Fin 64) :
      weightD * G.avg g β (G.east (x,i) * G.east (x,j)) -
        (0.000001 + if i = j then 0.059 else 0) ≤
      if i = j then 0 else distribution n d 64 g β (pair x i * (pair x j)ᵀ) := by
    by_cases he : i = j
    · subst j
      rw [ite_eq_left rfl,ite_eq_left rfl,east,Rep.x_x,map_smul,smul_eq_mul]
      have hp := ((G.law g β).proj_le (G.site (x,i)).P_proj).1
      linarith only [mul_le_mul_of_nonneg_left hp
        (show 0 ≤ weightD by linarith only [weight_range.1]),weight_range.2]
    · have ht := G.completed (G.cold hg.le hb hc) hg.le hi (x,i) (x,j)
      rw [ite_eq_right he,ite_eq_right he,← actual hd hn,← physical_D hd hn,← physical_D hd hn]
      simpa only [Prod.mk.injEq,he,and_false,ite_false] using ht
  have ht := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => hh i j
  simp only [sum_sub_distrib,← Finset.mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_ofNat,sum_add_distrib,sum_ite_eq,mem_univ,ite_true] at ht
  have hz : transverseCorr g β x x = (1/4096:ℝ) *
      ∑ i, ∑ j, G.avg g β (G.east (x,i) * G.east (x,j)) := by
    rw [transverseCorr,← actual hd hn]
    exact bilinear_avg _ (fun i => G.east (x,i)) (fun j => G.east (x,j))
  rw [hz,distinctCorr]
  linarith only [ht]

include hd hn in
theorem off_cell_pair (hg : 0 < g) (hi : g ≤ 10^(-18:ℤ)) (hb : 0 < β)
    (hc : 1 ≤ β*g^2) :
    0.016 * volume n d ≤ ∑ x : Grid n d, distinctCorr g β x := by
  have hv := transverse_bound hd hn hg hi hb hc
  have hh := sum_le_sum (s := univ) (fun x _ =>
    distinct_cell hd hn hg hi hb (by linarith only [hc]) x)
  rw [sum_sub_distrib,← Finset.mul_sum,sum_const,card_univ,nsmul_eq_mul] at hh
  change weightD * strengths n d g β - volume n d * 0.001 ≤ _ at hh
  refine le_trans ?_ hh
  have ht := mul_le_mul weight_range.1.le hv
    (mul_nonneg (by norm_num) (volume_pos n d).le) (by linarith only [weight_range.1])
  linarith only [ht,volume_pos n d]

end Crystal
end Plaquette
