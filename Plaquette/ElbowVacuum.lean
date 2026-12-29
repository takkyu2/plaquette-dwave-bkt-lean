module

public import Plaquette.ElbowSym
public import Plaquette.ElbowCharge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Transport of the full uncut electronic current sum, without a winding projection. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Elbow
open Filter Topology Harmonic Seed.Coat Coarse.Choices Polymer Veil Arbor
open scoped Classical
variable {n d D i : ℕ} {a b r t : ℝ} {x y : Site n} {e f : Bond n}
  {A B S T : Part n} {u v j : Current n}
variable {p q : Mark n} {P Q : Group n} {l : Form}
variable {F : Family n}

open Seed.Pool
variable {π : Coarse.Picture n} (g : Track.Primal π)

theorem ray_move (x y z : Site n) :
    Veil.ray (g.move x) (g.move y) (g.move z) = Veil.ray x y z := by
  simp [Veil.ray,g.move.injective.eq_iff]

theorem push_balance (u : Current n) (x : Site n) :
    balance (rotate π u) (g.move x) = (if g.time then -1 else 1)*balance u x := by
  rw [balance,balance,← Equiv.sum_comp (onBond π),Finset.mul_sum]
  refine sum_congr rfl fun e _ => ?_
  have he := ray_move g e.1 (tip e) x
  rw [g.depart,g.toTip] at he
  rw [rotate_at,g.sign,← he]
  cases g.rev e <;> cases g.time <;> simp [Veil.ray,Coarse.signed] <;> ring

include g in
theorem push_closed (u : Current n) : closed (rotate π u) ↔ closed u := by
  rw [Veil.closed_iff,Veil.closed_iff,g.move.surjective.forall]
  simp only [push_balance g]
  cases g.time <;> simp

def uncut (l : Form) (F : Family n) (p : Mark n) :=
  ∑' j, if closed j then F {first l p} univ (j+jump l p) else 0

theorem spin_uncut (l : Form) (hf : Covariant F) (p : Mark n) :
    uncut l F (spin g l p) = uncut l F p := by
  rw [uncut,uncut,← (rotate π).tsum_eq]
  refine tsum_congr fun j => ?_
  rw [push_closed g,spin_jump,← rotate_add]
  have he := hf g {first l p} univ (j+jump l p) (by intro e h;exact (h (mem_univ _)).elim)
  have hc : carry π univ = univ := by
    ext e
    obtain ⟨e,rfl⟩ := (onBond π).surjective e
    rw [carry,pass_mem]
    simp
  rw [hc,image_singleton,first,← spin_terminal] at he
  simp only [first,show (spin g l p).1 = Stem.spin g p.1 from rfl,he]

end Elbow
end Plaquette
