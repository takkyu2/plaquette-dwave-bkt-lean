module

public import Plaquette.IrisAtom
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.FinCases

/-! Transport of diagonal-odd molecular orbitals under a rotation and a reflection. -/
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


def crossed (b j k : Bool) := xor k (b && j)

def relay (b : Bool) : FLink ≃ FLink where
  toFun e := (!e.1,crossed b e.1 e.2.1,crossed b e.1 e.2.2)
  invFun e := (!e.1,crossed b (!e.1) e.2.1,crossed b (!e.1) e.2.2)
  left_inv := by rintro ⟨j,i,k⟩;cases b <;> cases j <;> cases i <;> cases k <;> rfl
  right_inv := by rintro ⟨j,i,k⟩;cases b <;> cases j <;> cases i <;> cases k <;> rfl

theorem endpt_image (b j k : Bool) :
    atomic b (endpt j k) = endpt (!j) (crossed b j k) := by
  revert b j k;decide

def wires (m : ℕ) (b : Bool) : Channel m ≃ Channel m :=
  (swapCopy m).prodCongr ((swapCopy m).prodCongr (relay b))

theorem weight (w : ℝ) (b j i k : Bool) :
    w*pm (crossed b j i)*pm (crossed b j k) / 2 = w*pm i*pm k / 2 := by
  cases b <;> cases j <;> cases i <;> cases k <;> simp [pm,crossed]

theorem via (b : Bool) (w : ℝ) (x y : Bead r) (e : Channel m) :
    act (rotate r m b) (viaF w x y e) = viaF w x y (wires m b e) := by
  rcases e with ⟨l,s,j,i,k⟩
  change ((x,swapCopy m l,atomic b (endpt j i)),(y,swapCopy m s,atomic b (endpt j k)),
    w*pm i*pm k/2) = ((x,swapCopy m l,endpt (!j) (crossed b j i)),
      (y,swapCopy m s,endpt (!j) (crossed b j k)),w*pm (crossed b j i)*pm (crossed b j k)/2)
  rw [endpt_image,endpt_image,weight]

abbrev Core := (Fin 4 × Bool) ⊕ Bool

def slots (b : Bool) : Core ≃ Core :=
  ((turn b).prodCongr (Equiv.refl _)).sumCongr
    (Equiv.mk Bool.not Bool.not Bool.not_not Bool.not_not)

theorem core_image (b s : Bool) (d t : ℝ) (k : Core) :
    act (atomic b) (core d t s k) = core d t (!s) (slots b k) ∨
    act (atomic b) (core d t s k) = rev (core d t (!s) (slots b k)) := by
  rcases k with ⟨j,i⟩|j
  · left
    have h : atomic b (.inr (if B j then 1 else 0)) =
        .inr (if B (turn b j) then 1 else 0) := by revert b j;decide
    cases i
    · change ((.inl (turn b j) : Atom),atomic b (.inr (if B j then 1 else 0)),(1:ℝ)) =
        (.inl (turn b j),.inr (if B (turn b j) then 1 else 0),1)
      rw [h]
    rfl
  have hw : pm (!s)*pm (!j)*d = pm s * pm j * d := by
    cases s <;> cases j <;> simp [pm]
  change act (atomic b) (endpt j false,endpt j true,pm s*pm j*d) =
      (endpt (!j) false,endpt (!j) true,pm (!s)*pm (!j)*d) ∨
    act (atomic b) (endpt j false,endpt j true,pm s*pm j*d) =
      (endpt (!j) true,endpt (!j) false,pm (!s)*pm (!j)*d)
  simp only [act,endpt_image,hw]
  cases b <;> cases j <;> first | left; rfl | right; rfl

end Sevenfold

end Iris
end Plaquette
