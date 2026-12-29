module

public import Plaquette.PictureTensor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Generators needed for the scalar recursion. Dual field inversion is recorded independently. -/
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


def same (n : ℕ) : Frame n :=
  ⟨Equiv.refl _,Equiv.refl _,fun _ => false,fun _ _ _ => rfl⟩

def relocate (o : Site n) : Frame n where
  site := ⟨fun x => x+o,fun x => x-o,fun _ => add_sub_cancel_right ..,fun _ => sub_add_cancel ..⟩
  dir := Equiv.refl _
  rev := fun _ => false
  axes := by intro i x y; simp [signed]

def exchange (n : ℕ) : Frame n where
  site := Equiv.prodComm _ _
  dir := ⟨(!·),(!·),Bool.not_not,Bool.not_not⟩
  rev := fun _ => false
  axes := by intro i x y; cases i <;> rfl

def reverseX (n : ℕ) : Frame n where
  site := ⟨fun x => (-x.1,x.2),fun x => (-x.1,x.2),by intro x; simp,by intro x; simp⟩
  dir := Equiv.refl _
  rev := (!·)
  axes := by
    intro i x y
    cases i
    · change -x.1 - -y.1 = -(x.1-y.1)
      abel
    rfl

open scoped ComplexConjugate

def frameOnly (f : Frame n) : Picture n :=
  ⟨f,false,false,RingHom.id _,fun _ => rfl,fun _ => rfl⟩

def reverseAll (n : ℕ) : Picture n :=
  ⟨same n,true,true,RingHom.id _,fun _ => rfl,fun _ => rfl⟩

def conjugate (n : ℕ) : Picture n :=
  ⟨same n,false,true,(starRingEnd ℂ),Complex.conj_ofReal,fun x => (Complex.exp_conj x).symm⟩

structure Uniform (j : ℕ) (F : Batch n) : Prop where
  trans : ∀ o, (frameOnly (relocate o)).Carries j F
  swap : (frameOnly (exchange n)).Carries j F
  mirror : (frameOnly (reverseX n)).Carries j F
  flip : (reverseAll n).Carries j F
  real : (conjugate n).Carries j F

end Coarse
end Plaquette
