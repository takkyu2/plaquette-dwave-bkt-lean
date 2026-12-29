module

public import Plaquette.RoseApart
public import Plaquette.RoseAllow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Boundary weights and the two oriented image planes. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Surface
open Tensor
namespace Rose
set_option synthInstance.maxSize 4096

open Crystal Canopy
variable {n d : ℕ} {T : Type} [DecidableEq T] [Fintype T] {r : T → T}
    {a : Fin n} {b : Cycle d} {A : Pair T}
variable {τ α : Type} [Fintype τ] [DecidableEq τ] [Nonempty τ]
    {H : α → Sq τ} {l : List α} {F : Grid n d × T → Duo τ α} {D Z : ℝ}
    {S : Type} [Fintype S] {U : S → Pair T}
open Mirror
open Flow (length length_pos)


def pin (a : Fin n) (d : ℕ) (A : Pair T) (b e : Bool) (i : Edge a d × T) :=
  if i.1.1 = b then shoot a d A e (i.1.2,i.2) else 0

def gapPin (a : Fin n) (d : ℕ) (A : Pair T) (e : Bool) :=
  pin a d A false e - pin a d A true e

def leftAt (i : Cycle d) (m : Bool) := if m then i+half d else i+1

def rightAt (i : Cycle d) (m : Bool) := if m then i+half d+1 else i

theorem fronts (i : Cycle d) (m : Bool) : ahead (i+1) (bank d m) = leftAt i m ∧
    Crystal.back (i+1) (bank d m) = rightAt i m := by
  cases m
  · simp [leftAt,rightAt,ahead,Crystal.back,bank]
  · have he : (d : Cycle d)+1 = half d := by rw [half,Nat.cast_add,Nat.cast_one]
    have hn : -half d = half d := (neg_eq_of_add_eq_zero_left (full d))
    simp only [bank,ite_true,ahead,Crystal.back,Fin.val_last,rightAt,leftAt]
    constructor
    · rw [← he]; abel
    · rw [← hn,← he]; abel

theorem pin_ray (a : Fin n) (i : Cycle d) (r : T → T) (A : Pair T) (m e : Bool) :
    panel (routed a i r) (hit a) (pin a d A m e) = ray a i r A (bank d m) e := by
  unfold panel
  rw [← Equiv.sum_comp (Equiv.prodAssoc Bool (Crystal.Slice a d) T).symm,
    Fintype.sum_prod_type,sum_eq_single m]
  · simp only [Equiv.prodAssoc_symm_apply,pin,ite_true]; rfl
  · intro b _ h
    simp [pin,h]
  · simp

theorem pin_left (a : Fin n) (i : Cycle d) (r : T → T) (A : Pair T) (m e : Bool) :
    panel (routed a (i+1) r) (hit a) (pin a d A m e) false =
      -act (layers a d A (leftAt i m) e) := by rw [pin_ray,ray_left,(fronts i m).1]

theorem pin_right (a : Fin n) (i : Cycle d) (hr : Function.Involutive r)
    (ha : Flip r A) (m e : Bool) :
    panel (routed a (i+1) r) (hit a) (pin a d A m e) true =
      if e then act (layers a d A (rightAt i m) e) else -act (layers a d A (rightAt i m) e) := by
  rw [pin_ray,ray_right a _ hr ha,(fronts i m).2]

end Rose
end Surface
end Plaquette
