module

public import Plaquette.CutGrid
import Mathlib.Tactic.Ring

/-! The staggered cell sign and the real pi-flux link signs in the periodic crystals. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Crystal
open Mirror
variable {n d : ℕ}

def symbol (r : ℕ) (x : Grid n d) := ∏ i, if i.val < r then tone (x i) else 1

def paint (x : Grid n d) := symbol n x
def direction (a : Fin n) (x : Grid n d) := symbol a.val x

theorem symbol_sq (r : ℕ) (x : Grid n d) : symbol r x * symbol r x = 1 := by
  rw [symbol,← prod_mul_distrib]
  exact prod_eq_one fun _ _ => by split <;> simp [tone_sq]

theorem symbol_independent (r : ℕ) (a : Fin n) {x y : Grid n d}
    (he : ∀ i, i ≠ a → x i = y i) (ha : r ≤ a.val) :
    symbol r x = symbol r y := by
  refine prod_congr rfl fun i _ => ?_
  split
  · next h => rw [he i (by rintro rfl; omega)]
  · rfl

theorem symbol_toggle (r : ℕ) (a : Fin n) {x y : Grid n d}
    (he : ∀ i, i ≠ a → x i = y i) (ha : tone (x a) = -tone (y a)) (hr : a.val < r) :
    symbol r x = -symbol r y := by
  rw [symbol,symbol,← mul_prod_erase _ _ (mem_univ a),← mul_prod_erase _ _ (mem_univ a),
    ite_eq_left hr,ite_eq_left hr,ha,neg_mul]
  congr 2
  exact prod_congr rfl fun i hi => by rw [he i (mem_erase.mp hi).1]

variable (a : Fin n) (b : Cycle d)

def s (a : Fin n) (t : Slice a d) := direction a (cell a 0 t)

theorem s_sq (t : Slice a d) : s a t * s a t = 1 := symbol_sq _ _

def stripe (A : Type) : Signs (Slice a d × A) :=
  ⟨fun w => s a w.1,fun w => s_sq a w.1⟩

theorem normal (z : Cycle d) (t : Slice a d) : direction a (cell a z t) = s a t :=
  symbol_independent _ a (fun i hi => by rw [cell_idx _ _ _ hi,cell_idx _ _ _ hi]) le_rfl

theorem color_flip (j : Fin (d+1)) (t : Slice a d) :
    paint (cell a (back b j) t) = -paint (cell a (ahead b j) t) :=
  symbol_toggle _ a (fun i hi => by rw [cell_idx _ _ _ hi,cell_idx _ _ _ hi])
    (by rw [cell_ax,cell_ax,tone_back]) a.isLt

theorem transverse {i : Fin n} (x : Grid n d) :
    direction a (step i x) = if i.val < a.val then -direction a x else direction a x := by
  split
  · next h =>
    exact symbol_toggle _ i (fun j hj => by rw [step,ite_eq_right hj])
      (by rw [step,ite_eq_left rfl,tone_next]) h
  · next h =>
    exact symbol_independent _ i (fun j hj => by rw [step,ite_eq_right hj]) (le_of_not_gt h)

theorem step_stripe (t : Slice a d) (i : Trans a) :
    s a (step i t) = if i.val.val < a.val then -s a t else s a t := by
  rw [s,← across,transverse a,normal]

theorem flip_link (j : Fin (d+1)) (t : Slice a d) (i : Trans a) :
    -(s a t * s a (step i t)) * direction i.val (cell a (ahead b j) t) =
    direction i.val (cell a (back b j) t) := by
  have he (k : Fin n) (hk : k ≠ a) :
      cell a (back b j) t k = cell a (ahead b j) t k := by
    rw [cell_idx _ _ _ hk,cell_idx _ _ _ hk]
  rw [step_stripe]
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne i.property) with h|h
  · rw [ite_eq_left h,mul_neg,s_sq,neg_neg,one_mul]
    exact (symbol_independent _ a he h.le).symm
  · rw [ite_eq_right h.not_gt,s_sq,neg_mul,one_mul]
    exact (symbol_toggle _ a he (by rw [cell_ax,cell_ax,tone_back]) h).symm

end Crystal
end Plaquette
