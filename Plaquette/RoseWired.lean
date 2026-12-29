module

public import Plaquette.RosePin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Real charge signs in a bilinear with one factor in each half. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Surface
open Tensor
namespace Rose
set_option synthInstance.maxSize 4096

variable {I J E : Type} [DecidableEq J] [Fintype J] [Fintype E]
    {p : Bool → I → J} {j : E → I}
    {X Y : Pair E} {u v x y : Pair J}
    {φ : Form J} {V : E → Prop} {q Q N : ℝ}

structure Wired (p : Bool → I → J) (j : E → I) (X : Pair E) (u v : Pair J) : Prop where
  left : ∀ e, panel p j (X e) false = -act (u e)
  right : ∀ e, panel p j (X e) true = if e then act (v e) else -act (v e)

omit [Fintype J] in
theorem panel_sub (p : Bool → I → J) (j : E → I) (c d : Line E) :
    panel p j (c-d) = panel p j c - panel p j d := by
  rw [panel,panel,panel,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  ext; simp [sub_mul]

omit [Fintype J] in
theorem panel_neg (p : Bool → I → J) (j : E → I) (c : Line E) :
    panel p j (-c) = -panel p j c := by
  rw [panel,panel,← Finset.sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  ext; simp

omit [Fintype J] in
theorem Allows.neg {c : Line E} (h : Allows p j φ q Q N V c) :
    Allows p j φ q Q N V (-c) := by
  constructor
  · simpa using h.localize
  · simpa using h.cost
  · rw [stamp,panel_neg,Pi.neg_apply,Pi.neg_apply,neg_pair]; exact h.size

theorem Wired.sub (hx : Wired p j X u v) (hy : Wired p j Y x y) :
    Wired p j (X-Y) (u-x) (v-y) := by
  constructor
  · intro e
    simp only [Pi.sub_apply,panel_sub,hx.left,hy.left,map_sub]; abel
  · intro e
    simp only [Pi.sub_apply,panel_sub,hx.right,hy.right,map_sub]
    cases e <;> simp; abel

theorem Wired.mix (hx : Wired p j X u v) (hy : Wired p j Y x y) :
    (∑ e : Bool, stamp p j (X e) (Y (!e))) = -wedge u y := by
  simp only [Fintype.sum_bool,stamp,hx.left,hy.right,Bool.not_true,Bool.not_false,
    ite_true,Bool.false_eq_true,ite_false,neg_l,neg_r,neg_neg,wedge]
  abel

theorem Wired.size (hx : Wired p j X u v) (φ : Form J) (e : Bool) :
    |φ (stamp p j (X e) (X e))| = |φ (act (u e) * act (v e))| := by
  cases e <;> simp only [stamp,hx.left,hx.right,ite_true,Bool.false_eq_true,ite_false,
    neg_l,neg_r,neg_neg,map_neg,abs_neg]

end Rose
end Surface
end Plaquette
