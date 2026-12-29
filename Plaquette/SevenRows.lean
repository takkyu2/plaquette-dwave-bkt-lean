module

public import Plaquette.SevenRule
public import Plaquette.PackedTable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! A rank-two barrier at two occupation words. The diagonal penalties
only enter the gap proof, and are absent from the physical Hamiltonian. -/
@[expose] public section
open Finset
namespace Plaquette
namespace Seven

def fine (s : Word) : ℤ := if s.val == 14349 || s.val == 2040 then 16000 else 0

noncomputable def rows (s : Word) : Rw :=
  (s,12477 + fine s) :: center.row s

noncomputable def audit (P : Forge.Table 16384) (n : ℕ) : Bool :=
  let s : Word := ⟨n % 16384, Nat.mod_lt _ (by decide)⟩
  P.audit s (rows s)

def segment (f : ℕ → Bool) (start : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => f (start+k) && segment f start k

theorem segment_ok {f : ℕ → Bool} {i n k : ℕ} (h : segment f i n = true)
    (l : i ≤ k) (u : k < i+n) : f k = true := by
  induction n with
  | zero => omega
  | succ j ih =>
    rw [segment,Bool.and_eq_true] at h
    rcases lt_or_eq_of_le (show k ≤ i+j by omega) with a | a
    · exact ih h.2 a
    · exact a.symm ▸ h.1

end Seven
end Plaquette
