module

public import Plaquette.AlcovePart
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NoncommRing

/-! Bound the expectation of every directed bond insertion in a conditioned Gibbs state. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

open Matrix Tensor NormedSpace Local Cellar.Duo Square
namespace Alcove
set_option synthInstance.maxSize 4096
variable {τ : Type} [Fintype τ] [DecidableEq τ] {n r m q : ℕ}
    {l : Levels} {U d β g lam b : ℝ} {j k : ℤ}
    {f : Amplify (Space n r m) τ} {V : Bond n → Sq τ} {Y : Sq τ}

variable [Nonempty τ] {e : Bond n} {B : Sq τ} {c : ℝ}

theorem test (h : Across f e B c) {K : Sq τ} {P : Sq τ} (hK : State K P) {l : Levels} {s : ℝ} (hs : 0 ≤ s)
    (hq : ∀ z : Face r m, Real.sqrt
      (mean K P (ambient (place e.1 z) f (high l))) ≤ s) :
    |mean K P B| ≤ 2*c*s := by
  induction h with
  | @atom A d hb ho z he =>
    have hd : 0 ≤ d := by
      obtain ⟨i⟩ := (inferInstance : Nonempty τ)
      exact (sum_nonneg (fun _ _ => abs_nonneg _)).trans (hb.1 i)
    have hp := ambient_high (place e.1 z) f l
    refine (active_bound hK hp hb hd ?_).trans
      (mul_le_mul_of_nonneg_left (hq z) (by positivity))
    rw [high,map_sub,map_one,sub_sub_cancel]
    exact he l
  | add _ _ ih ik =>
    rw [map_add]
    exact (abs_add_le _ _).trans ((add_le_add ih ik).trans_eq (by ring))
  | sum d _ ih =>
    rw [map_sum]
    exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum ih).trans_eq
      (by rw [Finset.mul_sum,Finset.sum_mul]))
  | smul t _ ih =>
    rw [map_smul,smul_eq_mul,abs_mul]
    exact (mul_le_mul_of_nonneg_left ih (abs_nonneg t)).trans_eq (by ring)
  | tr _ ih => rw [mean_sym hK]; exact ih
  | mono _ he ih => exact ih.trans (by gcongr)


end Alcove
end Plaquette
