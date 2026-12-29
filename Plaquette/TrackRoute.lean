module

public import Plaquette.TrackLeg
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The simple graph, four incidence slots, and the two signed families of shifts. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Track
open Cellar Wire Square Beads Harmonic
variable {n r m q : ℕ} {a b : Bool} {x y : Site n} {i j : Fin (r+1)}

variable {e f : Bond n} {p t : Leg n r} {u v : Point n r}

def socket (v : Point n r) (p : Leg n r) : Bool × Bool :=
  (p.1.2,decide (v = start p))

theorem socket_inj (A : Finset (Leg n r)) (v : Point n r) :
    Set.InjOn (socket v) (↑(incident A (fun p => {start p,finish p}) v)) := by
  intro p hp t ht he
  simp only [mem_coe,mem_incident,mem_insert,mem_singleton] at hp ht
  simp only [socket,Prod.mk.injEq,decide_eq_decide] at he
  by_cases h : v = start p
  · exact start_unique (h.symm.trans (he.2.mp h)) he.1
  exact finish_unique ((hp.2.resolve_left h).symm.trans (ht.2.resolve_left (mt he.2.mpr h))) he.1

def layout (n : ℕ) (hr : 2 ≤ r) : RouteMap (Point n r) (Leg n r) where
  src := start
  dst := finish
  diff := start_diff hr
  inj := no_double hr
  degree A v := by
    simpa using card_le_card_of_injOn (t:=(univ:Finset (Bool×Bool))) (socket v)
      (fun _ _ => mem_univ _) (socket_inj A v)

def toggle (o : ShiftSet q) : ShiftSet q := (!o.1,o.2)
def turn (m : ℕ) (o : ShiftSet q) : Equiv.Perm (Copy m) where
  toFun i := mate i o.1 o.2
  invFun i := mate i (!o.1) o.2
  left_inv i := mate_inverse ..
  right_inv i := by simpa using mate_inverse i (!o.1) o.2

def offsets (hm : 2*q+1 < m+1) : Shifts (Label m) (ShiftSet q) where
  image := turn m
  free i := by
    intro o b he
    exact offset_inj hm (a₁:=o) (a₂:=b) (add_left_cancel
      (show i.2 + offset m o.1 o.2 = i.2 + offset m b.1 b.2 from
        congrArg (fun t : Copy m => t.2) he))

end Track
end Plaquette
