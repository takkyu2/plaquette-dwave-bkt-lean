module

public import Plaquette.MolTrackJoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Exact elimination of the internal current variables of a chain. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open scoped Plaquette.Seven
open Plaquette.Cellar

namespace Track
open Plaquette.Track Plaquette.Mol.Cellar Plaquette.Mol.Cellar.Wire Square Beads Harmonic
open Plaquette.Cellar.Wire (RouteMap)
variable {n r m q : ℕ} {a b : Bool} {x y : Site n} {i j : Fin (r+1)}

variable {e f : Bond n} {p t : Leg n r} {u v : Point n r}

variable (hr : 2 ≤ r) {w : Freq (Leg n r)} {z : Current n}

open Matrix Tensor NormedSpace
variable {J O ρ : Type} [DecidableEq J] [Fintype J] [DecidableEq O] [Fintype O]
  [Fintype ρ] [DecidableEq ρ]
  (P : Tuning) (S : Shifts J O) (L : Seating (Point n r) J ρ) (F : Point n r → ℕ → Crown.Tag J)
  {Y : Sq (Fock ρ)}

def signal (r : ℕ) (z : LinkField n) (p : Leg n r) : ℂ :=
  if p.2 = Fin.last r then z p.1 else 0

theorem phase_signal (w : Freq (Leg n r)) (z : LinkField n) :
    phase w (signal r z) = phase (record w) z := by
  rw [phase,Fintype.sum_prod_type,phase]
  refine sum_congr rfl fun e _ => ?_
  rw [sum_eq_single_of_mem (Fin.last r) (mem_univ _) (fun i _ hi => by simp [signal,hi])]
  simp [record,signal]

theorem unroll {X : (Leg n r → ℂ) → ℂ} {c : Freq (Leg n r) → ℂ} (h : Laurent X c)
    (hc : ∀ w, c w ≠ 0 → w = spread (Fin (r+1)) (record w)) :
    Laurent (fun z => X (signal r z)) (fun j => c (spread (Fin (r+1)) j)) := by
  intro z
  have hi : Function.Injective (spread (n:=n) (Fin (r+1))) :=
    fun _ _ he => congrArg record he
  have hs : HasSum (fun j => Complex.exp (phase (spread (Fin (r+1)) j) (signal r z)) *
      c (spread (Fin (r+1)) j)) (X (signal r z)) := by
    refine (hi.hasSum_iff (f:=fun w => Complex.exp (phase w (signal r z)) * c w) ?_).mpr
      (h (signal r z))
    intro w hw
    have he : c w = 0 := by
      by_contra hn
      exact hw ⟨record w,(hc w hn).symm⟩
    simp [he]
  simpa only [phase_signal,record_spread] using hs

end Track
end Mol
end Plaquette
