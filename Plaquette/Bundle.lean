module

public import Plaquette.PairSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A complete-graph energy estimate. The negative longitudinal
quadratic term absorbs the whole chemical bias. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
open scoped Matrix.Norms.L2Operator
namespace Lattice
open Tensor Local


namespace Net
variable {κ I E : Type} [Fintype κ] [DecidableEq κ] [DecidableEq I]
    [Fintype E] (G : Net κ I E)


open Crystal
variable {μ : Sq κ →ₗ[ℝ] ℝ} (h : Law μ)

omit [DecidableEq I] [Fintype E] in
theorem longitudinal (hh : Law μ) {A : Sq κ} (ha : Aᵀ = A) :
    -(zz/2)*μ (A*A) - 63*ff*μ A ≤ 204 := by
  have ht := hh.cauchy_sq 1 A
  rw [transpose_one,one_mul,one_mul,hh.one,ha,one_mul] at ht
  have hp : 0 ≤ μ (A*A) := (sq_nonneg _).trans ht
  have hf := pow_le_pow_left₀ (abs_nonneg _) ff_range 2
  rw [sq_abs] at hf
  linarith only [mul_le_mul_of_nonneg_right zz_range.1.le hp,hf,ht,sq_nonneg (66*μ A + 63*ff)]

def spinMean (b : Fin 64 → I) : Sq κ := (1/64:ℝ) • ∑ i, G.east (b i)

theorem spinMean_tr (b : Fin 64 → I) : (G.spinMean b)ᵀ = G.spinMean b := by
  simp only [spinMean,east,transpose_sum,transpose_smul,Rep.x_tr]

theorem potential_sum (v : Sq κ →ₗ[ℝ] ℝ) (b : Fin 64 → I) :
    (∑ i, ∑ j, G.potential v (b i) (b j)) =
      8192*jj*v (G.spinMean b * G.spinMean b) -
      zz * v ((∑ i, G.up (b i)) * ∑ j, G.up (b j)) -
      128*ff * v (∑ i, G.up (b i)) := by
  simp only [potential,spinMean,Matrix.smul_mul,Matrix.mul_smul,map_smul,smul_eq_mul,
    Finset.mul_sum,Finset.sum_mul,map_sum,sum_sub_distrib]
  simp only [← Finset.mul_sum,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_ofNat]
  have hv (u : Fin 64 → Sq κ) :
      (∑ i, ∑ j, v (u j * u i)) = ∑ i, ∑ j, v (u i * u j) := sum_comm
  rw [hv (fun i => G.east (b i)),hv (fun i => G.up (b i))]
  ring

include h in
theorem bundle (b : Fin 64 → I) :
    (∑ k : Pair 64, G.potential μ (b k.val.1) (b k.val.2)) ≤
      4096*jj*μ (G.spinMean b * G.spinMean b) + 204 := by
  have he := twice_sum (fun i j => G.potential μ (b i) (b j))
    (fun _ _ => G.potential_symm h _ _)
  rw [G.potential_sum] at he
  have hd := sum_nonneg (s := univ) (fun i _ => G.potential_diag h (b i))
  rw [sum_add_distrib,← Finset.mul_sum,← map_sum] at hd
  have hs : (∑ i, G.up (b i))ᵀ = ∑ i, G.up (b i) := by simp only [up,transpose_sum,Rep.z_tr]
  linarith only [he,hd,longitudinal h hs]

end Net
end Lattice
end Plaquette
