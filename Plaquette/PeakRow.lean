module

public import Plaquette.AnnularSum
public import Plaquette.Peaks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! Control the full matrix of pair labels using the same majorant in every channel. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace PairScale
open Filter Topology Matrix
set_option synthInstance.maxSize 4096
variable {n k : ℕ} {a t : ℝ}

def normalize {n : ℕ} {J : Type} [Fintype J] (U : Site n → J → Site n → J → ℝ) :
    Matrix (Site n × J) (Site n × J) ℝ :=
  Matrix.of fun i j => U i.1 i.2 j.1 j.2 / (Fintype.card J:ℝ)

variable {J : Type} [Fintype J] [Nonempty J] {U : Site n → J → Site n → J → ℝ}
  {r : ℝ}

omit [Nonempty J] in
theorem norm_symm (h : ∀ x i y j, U x i y j = U y j x i) : (normalize U).IsSymm := by
  ext i j
  rw [transpose_apply,normalize,of_apply,of_apply,h]

theorem per_row {f : Site n → ℝ} (h : ∀ x i y j, |U x i y j| ≤ f (y-x))
    (q : Site n × J) : ∑ p, |normalize U q p| ≤ ∑ y, f y := by
  rw [Fintype.sum_prod_type,← Equiv.sum_comp (Equiv.subRight q.1) f]
  refine sum_le_sum fun y _ => ?_
  have hc : 0 < (Fintype.card J:ℝ) := by positivity
  simp only [normalize,of_apply,abs_div,abs_of_pos hc,← Finset.sum_div,Equiv.subRight_apply]
  rw [div_le_iff₀ hc,mul_comm]
  simpa only [sum_const,card_univ,nsmul_eq_mul] using
    (sum_le_sum (s:=univ) fun j _ => h q.1 q.2 y j)

theorem signed_row {f : Site n → ℝ} (h : ∀ x i y j, f (y-x) ≤ U x i y j)
    (q : Site n × J) : ∑ y, f y ≤ ∑ p, normalize U q p := by
  conv_rhs => rw [Fintype.sum_prod_type]
  rw [← Equiv.sum_comp (Equiv.subRight q.1) f]
  refine sum_le_sum fun y _ => ?_
  have hc : 0 < (Fintype.card J:ℝ) := by positivity
  simp only [normalize,of_apply,← Finset.sum_div,Equiv.subRight_apply]
  rw [le_div_iff₀ hc,mul_comm]
  simpa only [sum_const,card_univ,nsmul_eq_mul] using
    (sum_le_sum (s:=univ) fun j _ => h q.1 q.2 y j)

theorem normal_bound (h : Peak (normalize U) r) (hs : (normalize U).IsSymm)
    (hu : ∀ x i y j, |U x i y j| ≤ 96*(1/2:ℝ)^R (y-x)) : |r| ≤ 3072 := by
  apply h.upper hs
  intro q
  refine (per_row (f:=fun y => 96*(1/2:ℝ)^R y) hu q).trans ?_
  rw [← Finset.mul_sum]
  linarith [normal_sum n]

theorem critical_bound (h : Peak (normalize U) r) (hs : (normalize U).IsSymm)
    (ht : t ≤ 1) (hu : ∀ x i y j, |U x i y j| ≤ (1+(R (y-x):ℝ))^(-t)) :
    |r| ≤ 8 * (side n:ℝ)^(2-t) := by
  exact h.upper hs fun q => (per_row (f:=fun y => (1+(R y:ℝ))^(-t)) hu q).trans
    (critical_sum n ht)

end PairScale
end Plaquette
