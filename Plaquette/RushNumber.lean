module

public import Plaquette.RushField
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Electron-number rotations on the full Fock space. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Charge
open Matrix NormedSpace Filter Topology
open scoped Matrix.Norms.L2Operator ComplexConjugate
variable {ι κ J : Type} [Fintype κ] [DecidableEq κ]
  {A B C D X Y W H : CM κ} {K R a b t u v : ℝ} {s : Bool} {z : ℂ}

variable [Fintype ι] [DecidableEq ι] [Fintype J] {P I E : Type} [Fintype P] [DecidableEq P]
  {n : ℕ} {f g : J → ι}

variable [Fintype I] [Fintype E] (c : Cell P I E) (β : ℝ) (w : Bond n → ℝ)

def tag (ι : Type) [DecidableEq ι] (t : ℝ) : CM (Fock ι) :=
  diagonal fun i => phase ((i.card:ℝ) * t)

omit [Fintype ι] in
theorem tag_conj (t : ℝ) : (tag ι t)ᴴ = tag ι (-t) := by
  simp [tag,Matrix.diagonal_conjTranspose,mul_neg,phase_neg]

theorem tag_add (t u : ℝ) : tag ι t * tag ι u = tag ι (t+u) := by
  simp only [tag,diagonal_mul_diagonal,mul_add,phase_add]

omit [Fintype ι] in
@[simp] theorem tag_zero : tag ι 0 = 1 := by simp [tag,phase,diagonal_one]

theorem tag_slide {M : Op ι} (h : Shift (charge fun _ => 1) M a) (t : ℝ) :
    liftR M * tag ι t = phase (-a*t) • (tag ι t * liftR M) := by
  ext i j
  rw [tag,mul_diagonal,Matrix.smul_apply,diagonal_mul,smul_eq_mul]
  by_cases he : M i j = 0
  · simp [he]
  have h' := h i j he
  simp [charge] at h'
  rw [← mul_assoc,← phase_add,show -a*t + i.card*t = j.card*t by rw [← h'];ring,mul_comm]

theorem tag_still {M : Op ι} (h : Shift (charge fun _ => 1) M 0) (t : ℝ) :
    Commute (tag ι t) (liftR M) := by
  have he := tag_slide h t
  simp [phase] at he
  exact he.symm

theorem tag_charged (t : ℝ) : Charged basic (tag ι t) t := by
  rintro ⟨i,b⟩
  have hi := create_shift order (fun _ => 1) i
  cases b
  · simpa [basic,free,sign] using tag_slide hi t
  simpa [basic,free,sign,real_adjoint] using tag_slide hi.transpose t

theorem tag_twist (t : ℝ) : Twist (field c β w) (tag _ t) := by
  refine ⟨?_,by rw [tag_conj,tag_add,neg_add_cancel,tag_zero],
    by rw [tag_conj,tag_add,add_neg_cancel,tag_zero]⟩
  refine Commute.smul_right (Commute.add_right (Commute.sum_right _ _ _ ?_)
    (Commute.sum_right _ _ _ ?_)) _
  · intro i _
    exact tag_still (onsite_shift c (fun _ => 1) i) t
  intro e _
  have h : Shift (charge fun _ => 1) (transfer c e) 0 := by
    have ha := transfer_shift c (fun _ => 1) e
    rw [sub_self] at ha
    exact ha
  exact ((tag_still h t).smul_right _).add_right
    ((tag_still (by simpa only [neg_zero] using h.transpose) t).smul_right _)

end Charge
end Plaquette
