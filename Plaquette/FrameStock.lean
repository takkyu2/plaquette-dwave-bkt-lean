module

public import Plaquette.FrameLap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Covariance of the real central modes and their normalization. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Coarse
open scoped Classical
open Polymer Test
open Height hiding flat

variable {n j k d : ℕ} {X Y : Label n} {o x y : Site n} {P Q : Packet n}
    {F : Batch n} {i l : Bool} {t : ℝ}


namespace Frame
variable (e : Frame n)

theorem pole (o x : Site n) : dot (e.site o) (e.site x) = dot o x := by
  simp [dot,Pi.single_apply,e.site.injective.eq_iff]

theorem central_at (o x : Site n) (i : Bool) :
    central (e.site o) (e.dir i) (e.site x) = signed (e.rev i) (central o i x) := by
  have he := e.pole (o-step i) x
  have hf := e.pole (o+step i) x
  rw [e.backward] at he; rw [e.forward] at hf
  rw [central_eq,central_eq]
  cases h : e.rev i <;> simp [h,signed,← sub_eq_add_neg] at he hf ⊢ <;> rw [he,hf]
  ring

theorem scalar (j : ℕ) (o : Site n) (i : Bool) :
    factor j (e.site o) (e.dir i) = factor j o i := by
  unfold factor bil Matrix.mulVec dotProduct
  congr 2
  rw [← Equiv.sum_comp e.site]
  refine sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum,Finset.mul_sum,← Equiv.sum_comp e.site]
  refine sum_congr rfl fun y _ => ?_
  simp only [e.central_at,e.keeps_stock j x y]
  cases e.rev i <;> simp [signed]
end Frame

end Coarse
end Plaquette
