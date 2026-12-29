module

public import Plaquette.SevenPop
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! Integer diagnostics for two trial states of charges six and eight.
The signed 8D operator uses only the four corners in cyclic order. -/
@[expose] public section
open Finset
namespace Plaquette
namespace Seven

def corner : Fin 4 → Fin 7 := ![0,2,1,3]
def cornerSlot (i : Fin 4) (b : Bool) : Orb := slot (corner i) b

noncomputable section
def pairD : Op Orb := D Fin.val cornerSlot
def twoUp (i j : Fin 4) : Rule := (up (cornerSlot i false)).mul (up (cornerSlot j true))
def bond (i : Fin 4) : Rule :=
  Rule.times ((-1)^i.val) ((twoUp i (i+1)).add (twoUp (i+1) i))
def pair8 := (bond 0).add ((bond 1).add ((bond 2).add (bond 3)))

theorem pair_eq : pairD = (1/8 : ℝ) • pair8.mat := by
  simp [pairD,pair8,bond,D,Fin.sum_univ_succ,singlet,Rule.times,Rule.add,Rule.mul,twoUp,up]
  norm_num
end

def word (k : ℕ) : Word := ⟨k % 16384,Nat.mod_lt _ (by decide)⟩
variable (v : Word → ℤ)
def component (n : ℕ) (s : Word) : ℤ := if inBand n s then v s else 0
noncomputable def state (n : ℕ) : Vec := unread (fun s => (component v n s : ℝ) / 10^16)

noncomputable def residue (n : ℕ) (s : Word) :=
  10^10 * Forge.act (component v n) (center.row s) + 124886614361146 * component v n s

noncomputable def testAt (n : ℕ) (s : Word) :=
  (!inBand n s) || decide ((residue v n s).natAbs ≤ 10^15)

noncomputable def stable (i : ℕ) := testAt v 3 (word i) && testAt v 4 (word i)
def size (n : ℕ) (s : Word) : ℤ := component v n s * component v n s
noncomputable def overlap (s : Word) : ℤ :=
  let a := component v 4 s
  if a == 0 then 0 else a * Forge.act (component v 3) (pair8.row s)

end Seven
end Plaquette
