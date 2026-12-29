module

public import Plaquette.BankUnit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Taking the matrix exponential respects every exact particle-number block. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Bank
open Matrix NormedSpace Harmonic Filter Topology Tensor
open scoped Matrix.Norms.Operator
variable {ι : Type} [DecidableEq ι] [Fintype ι]
  {n j k : ℕ} {P I E : Type} [Fintype P] [DecidableEq P] [Fintype I] [Fintype E]

variable {A B : CM (Full ι)}
namespace Invariant

theorem pow (h : Invariant A) (l : ℕ) : Invariant (A^l) := by
  induction l with
  | zero =>
    intro i j he
    have hv : i ≠ j := fun e => he (congrArg _ e)
    rw [pow_zero,Matrix.one_apply,ite_eq_right hv]
  | succ l ih =>
    intro i j he
    rw [pow_succ,Matrix.mul_apply]
    refine sum_eq_zero fun s _ => ?_
    by_cases hs : count i = count s
    · rw [h _ _ (hs ▸ he),mul_zero]
    rw [ih i s hs,zero_mul]

theorem heat (h : Invariant A) : Invariant (exp A) := by
  intro i j he
  have ht := exp_series_entry A i j
  simp only [fun l => h.pow l i j he,smul_zero] at ht
  exact ht.unique hasSum_zero

theorem heat_at (h : Invariant A) (j : ℕ) : toAt j (exp A) = exp (toAt j A) := by
  have he (l : ℕ) : toAt j (A^l) = (toAt j A)^l := by
    induction l with
    | zero => rw [pow_zero,pow_zero,unit]
    | succ l ih => rw [pow_succ,pow_succ,(h.pow l).mul_at,ih]
  ext i u
  refine HasSum.unique ?_ (exp_series_entry (toAt j A) i u)
  simp_rw [← he]
  exact exp_series_entry A (put i) (put u)

end Invariant

end Bank
end Plaquette
