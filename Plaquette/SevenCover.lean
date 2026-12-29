module

public import Plaquette.SevenRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! Combining closed Boolean leaves without reducing a 16K-deep recursion. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Seven
open Tensor Matrix

def Covers (f : ℕ → Bool) (a b : ℕ) : Prop := ∀ k : ℕ, a ≤ k → k < b → f k = true

theorem from_segment {f : ℕ → Bool} {a size : ℕ} (h : segment f a size = true) :
    Covers f a (a+size) := fun _ l u => segment_ok h l u

theorem Covers.join {f : ℕ → Bool} {a b c : ℕ}
    (h : Covers f a b) (k : Covers f b c) : Covers f a c := by
  intro n l u
  rcases lt_or_ge n b with e|e
  · exact h n l e
  · exact k n e u

theorem covered {P : Forge.Table 16384} (h : Covers (audit P) 0 16384) (i : Word) :
    P.audit i (rows i) = true := by
  have t := h i.val (Nat.zero_le _) i.isLt
  simpa only [audit,Nat.mod_eq_of_lt i.isLt] using t

end Seven
end Plaquette
