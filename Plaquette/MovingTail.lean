module

public import Plaquette.MovingBase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Continuity of one full step on exactly the domain where all ratios are defined. -/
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

variable {S T : Set ℝ} {P₀ Q₀ : ℝ → Packet n} {c : ℝ → ℂ}
    {p : ℝ → Batch n} {r : ℝ → ℝ}


def Solvent (j k : ℕ) (F : Batch n) (t : ℝ) :=
  ∀ E ⊆ slots n j,
    gas (mid k home) (basal ((basic j k F t).cash j)) E ≠ 0

variable (hp : Walks S j p) (hr : ContinuousOn r S)

include hp hr

theorem Walks.survivors (k : ℕ) (A : Finset (Slot n)) (ha : A ⊆ slots n j) :
    Moves S (fun x => Coarse.survivors j k home (basal (basic j k (p x) (r x)).source)
      ((basic j k (p x) (r x)).output j k) A) := by
  unfold Coarse.survivors
  refine moves_renew _ ?_ ?_ ha
  · rintro ⟨X,_|o⟩ hx
    · exact hp.left hr k (mem_slots.mp hx)
    exact hp.give hr k (mem_slots.mp hx) o
  intro U hu
  apply Moves.roll_on
  apply Moves.term
  rintro ⟨X,_|o⟩ hx
  · exact hp.source hr k (mem_slots.mp (hu hx))
  exact Moves.constant _ _

theorem Walks.tail (hn : ∀ x ∈ S, Solvent j k (p x) (r x)) (Y : Label n) :
    Moves S (fun x => (basic j k (p x) (r x)).tail j k Y) := by
  unfold Plan.tail errorGas nonlinear
  apply moves_pack
  intro A ha
  refine moves_higher ?_ hn (hp.survivors hr k) ha
  rintro ⟨X,_|o⟩ hx
  · exact hp.cash hr k (mem_slots.mp hx)
  exact continuousOn_const

theorem Walks.remainder (hn : ∀ x ∈ S, Solvent j k (p x) (r x)) :
    Walks S k (fun x => Coarse.remainder j k (p x) (r x)) := by
  intro X _
  simp only [Coarse.remainder,Pi.add_apply]
  refine Moves.add ?_ (hp.tail hr hn X)
  by_cases hx : X ∈ labels n j
  · simp only [restrictTo,hx,ite_true]; exact hp.left hr k hx
  simp only [restrictTo,hx,ite_false]
  exact Moves.constant _ _

end Coarse
end Plaquette
