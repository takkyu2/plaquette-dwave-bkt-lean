module

public import Plaquette.RoseShift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Bound on the commutator in terms of the two squared coefficient norms. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Surface
open Tensor
namespace Rose
set_option synthInstance.maxSize 4096

open Matrix Mirror Filter Topology Grove
open scoped Matrix.Norms.L2Operator

variable {E κ C α : Type} [Fintype κ] [Fintype C] [DecidableEq C]
    [Fintype E] [DecidableEq E] {l : List α} {f : E → Bool → Signal C α}
    {q : ℝ} {u v : Line E} {n : ℕ}

theorem shift_disjoint (h : Signals l f q) (hn : 0 < n) (hd : ∀ i, u i * v i = 0) :
    shift (press l f u n) (press l f v n) = 0 := by
  rw [shift_expand h hn]
  exact sum_eq_zero fun i _ => by rw [mul_comm,hd,zero_smul]

theorem shift_bound (h : Signals l f q) (hn : 0 < n) (u v : Line E) :
    ‖liftR (shift (press l f u n) (press l f v n))‖ ≤
      (∑ i, (u i)^2*q^2) + (∑ i, (v i)^2*q^2) := by
  rw [shift_expand h hn,liftR_sum,← sum_add_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  rw [liftR_smul,norm_smul,Real.norm_eq_abs,abs_mul]
  have he := (shift_size (pairOp l n (f i))).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (two_size h hn i) 2)
      (by norm_num))
  refine (mul_le_mul_of_nonneg_left he (by positivity)).trans ?_
  have hh := sq_nonneg (|v i| - |u i|)
  rw [sub_sq,sq_abs,sq_abs] at hh
  linarith only [mul_nonneg hh (sq_nonneg q)]

end Rose
end Surface
end Plaquette
