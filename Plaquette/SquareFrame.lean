module

public import Plaquette.PermPack
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Signed permutations of the axes of the torus, with translations. The chart law concerns only the interior. -/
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


def signed {T : Type} [Neg T] (b : Bool) (x : T) := if b then -x else x

structure Frame (n : ℕ) where
  site : Equiv.Perm (Site n)
  dir : Equiv.Perm Bool
  rev : Bool → Bool
  axes : ∀ i x y, coord (dir i) (site x - site y) = signed (rev i) (coord i (x-y))

theorem sign_sq (s : Bool) {T : Type} [InvolutiveNeg T] (x : T) :
    signed s (signed s x) = x := by cases s <;> simp [signed]

theorem rad_max {a : ℕ} : R x ≤ a ↔ ∀ i, rad (coord i x) ≤ a :=
  ⟨fun h i => (R_low i _).trans h,fun h => max_le (h false) (h true)⟩

theorem nearInt_rev (x : Coord n) (h : 2*rad x < side n) : nearInt (-x) = -nearInt x := by
  by_cases hx : x = 0
  · simp [hx,nearInt]
  have hp := x.val_lt
  have hz := ZMod.val_pos.mpr hx
  unfold rad at h
  unfold nearInt
  rw [ZMod.neg_val x,ite_eq_right hx]
  split_ifs <;> omega

namespace Frame
variable (e : Frame n)

theorem dist (x y : Site n) : R (e.site x-e.site y) = R (x-y) := by
  have hh (i : Bool) : rad (coord (e.dir i) (e.site x-e.site y)) = rad (coord i (x-y)) := by
    rw [e.axes]
    cases e.rev i <;> simp [signed,rad_neg]
  apply le_antisymm
  · refine rad_max.mpr fun i => ?_
    obtain ⟨l,rfl⟩ := e.dir.surjective i
    rw [hh]; exact R_low ..
  refine rad_max.mpr fun i => ?_
  rw [← hh]; exact R_low ..

theorem chart (i : Bool) (h : 2*R (x-o) < side n) :
    coordinate (e.site o) (e.dir i) (e.site x) = signed (e.rev i) (coordinate o i x) := by
  rw [coordinate,coordinate,e.axes]
  have he := R_low i (x-o)
  cases e.rev i
  · rfl
  simp [signed,nearInt_rev _ (show 2*rad (coord i (x-o)) < side n by omega)]

theorem forward (x : Site n) (i : Bool) :
    e.site (x+step i) = e.site x + signed (e.rev i) (step (e.dir i)) := by
  rw [← sub_eq_iff_eq_add']
  suffices ∀ a, coord (e.dir a) (e.site (x+step i) - e.site x) =
      coord (e.dir a) (signed (e.rev i) (step (e.dir i))) by
    have h₁ := this (e.dir.symm false)
    have h₂ := this (e.dir.symm true)
    rw [e.dir.apply_symm_apply] at h₁ h₂
    exact Prod.ext h₁ h₂
  intro a
  rw [e.axes,add_sub_cancel_left,coord_step]
  have hh : ∀ (b : Bool) (z : Site n), coord (e.dir a) (signed b z) =
      signed b (coord (e.dir a) z) := by
    intro b z; cases b <;> cases e.dir a <;> rfl
  rw [hh,coord_step]
  simp only [e.dir.injective.eq_iff]
  by_cases h : i=a
  · rw [h]
  simp [h,signed]

theorem backward (x : Site n) (i : Bool) :
    e.site (x-step i) = e.site x - signed (e.rev i) (step (e.dir i)) := by
  have h := e.forward (x-step i) i
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

end Frame

end Coarse
end Plaquette
