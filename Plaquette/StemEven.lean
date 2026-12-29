module

public import Plaquette.StemSym
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Charge reversal also preserves the coefficients away from the support of the argument. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Stem
open Filter Topology Harmonic Seed.Coat Coarse.Choices Polymer Veil Arbor
open scoped Classical
variable {n d D L i : ℕ} {a b r t : ℝ} {x y : Site n} {e f : Bond n}
  {F H : Errors n} {A B S T : Part n} {u v j : Current n}

variable {p q : Mark n} {P Q : Group n}

open Seed.Pool Coarse

theorem backward_edge (e : Bond n) : onBond (reverseAll n) e = e := by
  rcases e with ⟨x,_|_⟩ <;> rfl

theorem backward_current (j : Current n) : rotate (reverseAll n) j = -j := by
  funext e
  have hh := rotate_at (reverseAll n) j e
  rw [backward_edge] at hh
  exact hh.trans (by rcases e with ⟨x,_|_⟩ <;> rfl)

theorem backward_set (A : Part n) : carry (reverseAll n) A = A := by
  ext e
  have hh := pass_mem (onBond (reverseAll n)) e A
  rw [backward_edge] at hh
  exact hh

theorem even (D : ℕ) (t : ℝ) (h : Angular.EvenAt F) :
    Angular.EvenAt (addPaths D F t) := by
  intro A u
  have he := spin_active (Track.backward n) D A
  rw [backward_set] at he
  refine reindex _ he ?_
  intro P _
  rw [spin_shift,backward_current,← neg_add,h]

end Stem
end Plaquette
