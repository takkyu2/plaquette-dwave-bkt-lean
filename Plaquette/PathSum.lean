module

public import Plaquette.TwoCut
public import Plaquette.Shift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! The additive charge of a crossing history and its change under a pair contraction. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Surface
open Tensor Mirror
open scoped Kronecker


namespace Phase
variable {I : Type} [Fintype I]


variable {C α : Type} [Fintype C] [DecidableEq C]

variable {J : Type} [Fintype J]


def count (w : C → ℝ) : (l : List α) → Paths C l → ℝ
  | [] => fun _ => 0
  | _::l => fun (x : Fock C × Paths C l) => charge w x.1 + count w l x.2

theorem slot_shift (w f : C → ℝ) {r : ℝ} (h : ∀ i, f i ≠ 0 → w i = r) :
    Shift (charge w) (takeSlot f) (-r) := by
  apply Shift.sum
  intro i _
  by_cases hi : f i = 0
  · rw [hi,zero_smul]
    exact fun _ _ he => (he rfl).elim
  · rw [← h i hi]
    exact (create_shift order w i).transpose.smul _

theorem shift_kron {I J : Type} {A : Sq I} {B : Sq J} {w : I → ℝ} {v : J → ℝ}
    {a b : ℝ} (h : Shift w A a) (k : Shift v B b) :
    Shift (fun p : I × J => w p.1 + v p.2) (A ⊗ₖ B) (a+b) := by
  rintro ⟨i,j⟩ ⟨s,t⟩ he
  change A i s * B j t ≠ 0 at he
  change w i + v j - (w s + v t) = _
  linarith only [h i s (left_ne_zero_of_mul he),k j t (right_ne_zero_of_mul he)]

theorem shift_d {I : Type} [DecidableEq I] (w f : I → ℝ) : Shift w (diagonal f) 0 := by
  intro i j he
  have : i = j := Classical.byContradiction fun h => he (diagonal_apply_ne _ h)
  rw [this,sub_self]

theorem shift_id {I : Type} [DecidableEq I] (w : I → ℝ) : Shift w 1 0 := by
  simpa only [diagonal_one] using shift_d w (fun _ => 1)

theorem remove_shift (w : C → ℝ) (f : Signal C α) {r : ℝ} (h : ∀ u i, f u i ≠ 0 → w i = r)
    (l : List α) : Shift (count w l) (remove f l) (-r) := by
  induction l with
  | nil => rw [remove]; exact fun _ _ he => (he rfl).elim
  | cons u l ih =>
    rw [remove]
    apply Shift.add
    · have hk := shift_kron (slot_shift w _ (h u)) (shift_d (count w l) (stamp l))
      rw [add_zero] at hk
      exact hk
    · have hk := shift_kron (shift_id (charge w)) ih
      rw [zero_add] at hk
      exact hk

theorem pair_shift (w : C → ℝ) (f : Bool → Signal C α) {r : ℝ}
    (h : ∀ b u i, f b u i ≠ 0 → w i = r) (l : List α) (n : ℕ) :
    Shift (count w (subdivide n l)) (pairOp l n f) (-r + -r) := by
  have he (b : Bool) : Shift (count w (subdivide n l)) (linear l n (f b)) (-r) :=
    remove_shift w _ (fun u i hi => h b u i (right_ne_zero_of_mul hi)) _
  exact (he _).mul (he _)

end Phase

end Surface
end Plaquette
