module

public import Plaquette.IrisLink
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.FinCases

/-! Handle the orientation convention on unordered within-cell molecular pairs. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Iris
open Matrix
set_option synthInstance.maxSize 4096
variable {n r m q : ℕ}

namespace Sevenfold
open Molecule


variable (p : Copy m ≃ Copy m)

def straight (i j : Copy m) :=
  order i < order j ↔ order (p i) < order (p j)

theorem straight_self (i : Copy m) : straight p i i := by simp [straight]

theorem reversal {i j : Copy m} (h : ¬straight p i j) :
    order i < order j ↔ order (p j) < order (p i) := by
  have he : i ≠ j := by rintro rfl;exact h (straight_self p i)
  have hi := order_injective.ne he
  have hj := order_injective.ne (p.injective.ne he)
  unfold straight at h
  omega

theorem reverse_straight {i j : Copy m} (h : ¬straight p i j) : ¬straight p j i := by
  have he : i ≠ j := by rintro rfl;exact h (straight_self p i)
  have hi := order_injective.ne he
  have hj := order_injective.ne (p.injective.ne he)
  unfold straight at *
  omega

def flip (e : Channel m) : Channel m :=
  (e.2.1,e.1,e.2.2.1,e.2.2.2.2,e.2.2.2.1)

open Classical in
def settle (e : Channel m) : Channel m :=
  if straight p e.1 e.2.1 then e else flip e

theorem settle_twice (e : Channel m) : settle p (settle p e) = e := by
  by_cases h : straight p e.1 e.2.1
  · have he : settle p e = e := ite_eq_left h
    rw [he,he]
  have he : settle p e = flip e := ite_eq_right h
  have hf : settle p (flip e) = flip (flip e) := ite_eq_right (reverse_straight p h)
  rw [he,hf]
  rfl

def reorder (m : ℕ) (b : Bool) : Channel m ≃ Channel m :=
  (Equiv.mk (settle (swapCopy m)) (settle (swapCopy m))
    (settle_twice (swapCopy m)) (settle_twice (swapCopy m))).trans (wires m b)

theorem reverse_via (x : Bead r) (w : ℝ) (e : Channel m) :
    viaF w x x (flip e) = rev (viaF w x x e) := by
  rcases e with ⟨l,s,j,i,k⟩
  simp only [viaF,rev,flip]
  rw [mul_right_comm w (pm k)]

theorem flip_wire (e : Channel m) (b : Bool) :
    wires m b (flip e) = flip (wires m b e) := rfl

def factor (w : ℝ) (e : Channel m) :=
  if order e.1 < order e.2.1 then w else 0

theorem internal (w : ℝ) (b : Bool) (x : Bead r) (e : Channel m) :
    act (rotate r m b) (viaF (factor w e) x x e) =
      viaF (factor w (reorder m b e)) x x (reorder m b e) ∨
    act (rotate r m b) (viaF (factor w e) x x e) =
      rev (viaF (factor w (reorder m b e)) x x (reorder m b e)) := by
  rw [via]
  have he : reorder m b e = wires m b (settle (swapCopy m) e) := rfl
  rw [he,settle]
  by_cases h : straight (swapCopy m) e.1 e.2.1
  · left
    rw [ite_eq_left h,factor,factor,if_congr h rfl rfl]
    rfl
  right
  rw [ite_eq_right h,flip_wire,reverse_via,rev,rev]
  have hf : factor w e = factor w (flip (wires m b e)) :=
    if_congr (reversal (swapCopy m) h) rfl rfl
  rw [hf]

end Sevenfold

end Iris
end Plaquette
