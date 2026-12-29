module

public import Plaquette.TideOne
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Multilinearity for each of the four fields of a pair matrix. -/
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

def duo {A : Type} (a b : A) : Bool → A := fun s => if s then b else a

structure Test (f : Duo κ α → Sq κ) : Prop where
  left : ∀ {P : Type} [Fintype P] (c : P → ℝ) (A : P → α → Sq κ) (b : α → Sq κ),
    f (duo (∑ p, c p • A p) b) = ∑ p, c p • f (duo (A p) b)
  right : ∀ {P : Type} [Fintype P] (c : P → ℝ) (A : P → α → Sq κ) (b : α → Sq κ),
    f (duo b (∑ p, c p • A p)) = ∑ p, c p • f (duo b (A p))

variable [Nonempty κ]

theorem test_left (H : α → Sq κ) (l : List α) (A : Duo κ α) :
    Test (fun B => pair H l B A) := by
  constructor
  · intro P _ c B a
    let F := fun p : P => four (duo (B p) a) A
    apply Switched.result (i:=0) (G:=F)
    constructor
    · rfl
    intro j hj p
    fin_cases j <;> first | rfl | exact False.elim (hj rfl)
  · intro P _ c B a
    let F := fun p : P => four (duo a (B p)) A
    apply Switched.result (i:=1) (G:=F)
    constructor
    · rfl
    intro j hj p
    fin_cases j <;> first | rfl | exact False.elim (hj rfl)

theorem test_right (H : α → Sq κ) (l : List α) (A : Duo κ α) :
    Test (fun B => pair H l A B) := by
  constructor
  · intro P _ c B a
    let F := fun p : P => four A (duo (B p) a)
    apply Switched.result (i:=2) (G:=F)
    constructor
    · rfl
    intro j hj p
    fin_cases j <;> first | rfl | exact False.elim (hj rfl)
  · intro P _ c B a
    let F := fun p : P => four A (duo a (B p))
    apply Switched.result (i:=3) (G:=F)
    constructor
    · rfl
    intro j hj p
    fin_cases j <;> first | rfl | exact False.elim (hj rfl)

end Tide
end Surface
end Plaquette
