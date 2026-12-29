module

public import Plaquette.GemCorner
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-! A single entangled trial projection has a fixed positive relative trace on every disjoint block. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open scoped Plaquette.Seven Matrix.Norms.L2Operator
open Matrix Tensor Plaquette.Lattice
open Mol.Cellar

namespace Gem
open Plaquette.Cellar (Corner pack Separate pack_commute trace_peel tracial)
open Crown
open scoped Kronecker
variable {κ V : Type} [Fintype κ] [DecidableEq κ] [Fintype V]
    {L R : Rep κ} {l : Levels}

variable {Y : Sq κ}

theorem push_comm (hL : ∀ A, Commute Y (L.atSite A))
    (hR : ∀ A, Commute Y (R.atSite A)) (l : Levels) (Z : Sq Labels) :
    Commute Y (Duo.push L R l Z) := by
  rw [Duo.push_sum]
  exact Commute.sum_right _ _ _ fun _ _ => Commute.sum_right _ _ _ fun _ _ =>
    ((hL _).mul_right (hR _)).smul_right _

theorem trace_step (h : Apart L R) (hL : ∀ A, Commute Y (L.atSite A))
    (hR : ∀ A, Commute Y (R.atSite A)) (l : Levels) (p : 0 < Y.trace) :
    0 < (choose L R l * Y).trace := by
  have c := tracial (cell h l).mul (Y := Y) (fun A => push_comm hL hR l A) purePair
  have t : purePair.trace = 1 := normal
  change _ * (choose L R l * Y).trace = purePair.trace * ((cell h l).P * Y).trace at c
  rw [t,one_mul,cell_gate,Duo.bed2,Matrix.mul_assoc,trace_peel _ _ (fun A =>
    ((h.right (Duo.low_pass l) A).symm.mul_left (hL A))),trace_peel _ _ hR,ground_trace] at c
  exact pos_of_mul_pos_right (c.trans_gt (by positivity)) (by positivity)

theorem held (h : Apart L R) (l : Levels) :
    Duo.bed2 L R l * choose L R l = choose L R l := by
  rw [← cell_gate h,choose,← as_push h,Corner.left]

theorem left_held (h : Apart L R) (l : Levels) :
    Duo.oneP L l * choose L R l = choose L R l := by
  conv_lhs => rhs; rw [← held h]
  rw [← Matrix.mul_assoc,Duo.first,held h]

theorem right_held (h : Apart L R) (l : Levels) :
    Duo.oneP R l * choose L R l = choose L R l := by
  conv_lhs => rhs; rw [← held h]
  rw [← Matrix.mul_assoc,← Duo.opposite h,Duo.first,Duo.opposite h,held h]

theorem far {S : Rep κ} (hl : Apart S L) (hr : Apart S R) (l : Levels) (A : Op Orb) :
    Commute (S.atSite A) (choose L R l) := by
  rw [choose,Duo.push_sum]
  exact Commute.sum_right _ _ _ fun _ _ => Commute.sum_right _ _ _ fun _ _ =>
    ((hl.right (Duo.peg_even ..) A).mul_right (hr.right (Duo.peg_even ..) A)).smul_right _

def atCell (M : V × Bool → Rep κ) (l : Levels) (x : V) :=
  choose (M (x,false)) (M (x,true)) l

def Split (M : V × Bool → Rep κ) : Prop :=
  ∀ ⦃i j⦄, i ≠ j → Apart (M i) (M j)

variable {M : V × Bool → Rep κ} (h : Split M)
include h

omit [Fintype V] in
theorem inner (x : V) : Apart (M (x,false)) (M (x,true)) := h (by simp)

omit [Fintype V] in
theorem beside {x y : V} (e : x ≠ y) (a : Bool) (l : Levels) (A : Op Orb) :
    Commute ((M (x,a)).atSite A) (atCell M l y) :=
  far (h (by simp [e])) (h (by simp [e])) l A

omit [Fintype V] in
theorem separate (D : Finset V) (l : Levels) : Separate D (atCell M l) :=
  fun _ _ _ _ e => push_comm (fun _ => (beside h (Ne.symm e) _ _ _).symm)
    (fun _ => (beside h (Ne.symm e) _ _ _).symm) _ _

omit [Fintype V] in
theorem productive [Nonempty κ] (D : Finset V) (l : Levels) :
    0 < (pack D (atCell M l)).trace := by
  classical
  induction D using Finset.induction_on with
  | empty => simp [Fintype.card_pos]
  | @insert x D hx ih =>
    rw [(separate h _ _).insert_head hx]
    have hm (a : Bool) (A : Op Orb) : Commute (pack D (atCell M l)) ((M (x,a)).atSite A) :=
      (pack_commute fun y hy => beside h (by rintro rfl; contradiction) a l A).symm
    exact trace_step (inner h x) (hm false) (hm true) l ih

end Gem
end Mol
end Plaquette
