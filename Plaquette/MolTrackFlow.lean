module

public import Plaquette.TrackRoute
public import Plaquette.MolLineTake
public import Plaquette.MolQuantumRoll
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Charge balance on the interior of every subdivision forces a single integer current. -/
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

theorem start_middle (p : Leg n r) (e : Bond n) (k : Fin r) :
    middle e k = start p ↔ p = (e,k.succ) := by
  rcases p with ⟨f,i⟩
  cases i using Fin.cases <;> simp [eq_comm]

theorem finish_middle (p : Leg n r) (e : Bond n) (k : Fin r) :
    middle e k = finish p ↔ p = (e,k.castSucc) := by
  rcases p with ⟨f,i⟩
  cases i using Fin.lastCases <;> simp [eq_comm]

theorem balance_sum (w : Freq (Leg n r)) (v : Point n r) :
    balance (layout n hr) w v =
      (∑ p, dotV v (start p) * (w p:ℝ)) - ∑ p, dotV v (finish p) * (w p:ℝ) := by
  simp only [balance,LineSeries.flux,dropV,layout,neg_sub,sub_mul,sum_sub_distrib]

theorem balance_middle (w : Freq (Leg n r)) (e : Bond n) (k : Fin r) :
    balance (layout n hr) w (middle e k) = w (e,k.succ) - (w (e,k.castSucc):ℝ) := by
  rw [balance_sum]
  simp [dotV,start_middle,finish_middle]

def record (w : Freq (Leg n r)) : Current n := fun e => w (e,Fin.last r)

@[simp] theorem record_spread (z : Current n) : record (spread (Fin (r+1)) z) = z := rfl

theorem constant_on_leg (h : ∀ (e : Bond n) (k : Fin r), balance (layout n hr) w (middle e k) = 0) :
    w = spread (Fin (r+1)) (record w) := by
  have hh (e : Bond n) (i : Fin (r+1)) : w (e,i) = w (e,0) := by
    induction i using Fin.induction with
    | zero => rfl
    | succ k ih =>
      have hv := h e k
      rw [balance_middle,sub_eq_zero] at hv
      exact (Int.cast_injective (α:=ℝ) hv).trans ih
  funext ⟨e,i⟩
  exact (hh e i).trans (hh e (Fin.last r)).symm

end Track
end Mol
end Plaquette
