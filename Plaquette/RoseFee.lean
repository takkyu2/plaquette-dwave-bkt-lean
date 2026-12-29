module

public import Plaquette.RoseTariff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Applying the same-block fourth moment estimate twice by duality. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Surface
open Tensor
namespace Rose
set_option synthInstance.maxSize 4096

variable {I : Type} [Fintype I] [DecidableEq I]

variable {d : ℕ} {S : Type} [Fintype S]
open Crystal
open Flow (length length_pos length_card)

variable {φ : Form I} {V : Planes I d} {B w : ℝ}


def first (φ : Form I) (Y : Insert I) : Form I where
  toFun X := φ (X * Y)
  map_add' X W := by rw [add_mul,map_add]
  map_smul' s X := by rw [smul_mul_assoc,map_smul]; rfl

def last (φ : Form I) (X : Insert I) : Form I where
  toFun Y := φ (X * Y)
  map_add' Y W := by rw [mul_add,map_add]
  map_smul' s Y := by rw [mul_smul_comm,map_smul]; rfl

theorem Cost.charge {h : Test φ V B w} {X Y : Insert I} {p q : ℝ}
    (hx : Cost h X p) (hy : Cost h Y q) (hB : 0 ≤ B) :
    |φ (X * Y)| ≤ B*q*p := by
  apply hx.2 (first φ Y) _ (mul_nonneg hB hy.1)
  intro x y r s hr hs
  rw [mul_right_comm]
  exact hy.2 (last φ (wedge x y)) _
    (mul_nonneg hB (mul_nonneg (h.positive hr) (h.positive hs))) (fun hu hv => h.four hr hs hu hv)

end Rose
end Surface
end Plaquette
