module

public import Plaquette.TideDuplicate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! A bilinear test encoding insertion into an arbitrary ordered packet. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Surface
open Matrix Tensor Mirror Filter Topology NormedSpace
open scoped Kronecker Matrix.Norms.Operator
namespace Tide
set_option synthInstance.maxSize 4096

variable {I J κ α γ : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype κ] [DecidableEq κ]

open Grove
variable {H : α → Sq κ} {l : List α} {F : I → Duo κ α}

def added (F : I → Duo κ α) (A : Duo κ α) : Option I → Duo κ α
  | none => A
  | some i => F i

def varyPair (H : α → Sq κ) (l : List α) (F : I → Duo κ α) (A : Duo κ α) :=
  packet H l (added F A) univ

variable [Nonempty κ]

theorem varying (H : α → Sq κ) (l : List α) (F : I → Duo κ α) :
    Test (varyPair H l F) := by
  have hb : Grove.both (univ : Fock (Option I)) = univ := by ext; simp [Grove.both]
  constructor
  · intro P _ c B a
    let W := fun p : P => Grove.duo (added F (duo (B p) a))
    simp only [varyPair,packet,hb]
    apply Switched.result (i:=(none,false)) (G:=W)
    constructor
    · rfl
    rintro ⟨j,b⟩ hj p
    cases j <;> cases b <;> first | rfl | exact False.elim (hj rfl)
  · intro P _ c B a
    let W := fun p : P => Grove.duo (added F (duo a (B p)))
    simp only [varyPair,packet,hb]
    apply Switched.result (i:=(none,true)) (G:=W)
    constructor
    · rfl
    rintro ⟨j,b⟩ hj p
    cases j <;> cases b <;> first | rfl | exact False.elim (hj rfl)

def fresh {s : Fock I} {i : I} (h : i ∉ s) : Option s ↪ I where
  toFun x := Option.rec i (fun j => j.val) x
  inj' := by
    rintro (_ | j) (_ | k) he
    · rfl
    · exact False.elim (h (by rw [show i = k.val from he]; exact k.property))
    · exact False.elim (h (by rw [← show j.val = i from he]; exact j.property))
    exact congrArg some (Subtype.ext he)

end Tide
end Surface
end Plaquette
