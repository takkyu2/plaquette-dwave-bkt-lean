module

public import Plaquette.RoseAxis
public import Plaquette.RoseMove
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The second real charge contributes with the favourable sign at a mirror. -/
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

variable {P Y B w : ℝ} {φ : Form (Grid n d × T)}

theorem image (i : Cycle d) (V : Cut H l F r D a (i+1)) (hz : 0 < Z)
    (hr : Function.Involutive r) (ha : Flip r A) (m : Bool) :
    probe (obs H l F Z) (layers a d A) (leftAt i m) (rightAt i m) true ≤ 0 := by
  have hh := (panel_inside _ (hit a) (pin a d A m true)).positive V.frame l hz
  rw [pin_left,pin_right a _ hr ha,ite_eq_left rfl,neg_l,map_neg] at hh
  exact neg_nonneg.mp hh

omit [Fintype S] in
theorem pressure_eq (i : Cycle d) (s : S) (hr : Function.Involutive r) (ha : Flip r (U s))
    (φ : Form (Grid n d × T)) :
    φ (pressure a (i+1) r U s) = ∑ m : Bool,
      (probe φ (layers a d (U s)) (leftAt i m) (rightAt i (!m)) false -
       probe φ (layers a d (U s)) (leftAt i m) (rightAt i (!m)) true) := by
  rw [pressure,Fintype.sum_prod_type,map_sum]
  refine sum_congr rfl fun m _ => ?_
  rw [Fintype.sum_bool]
  simp only [fstDot,sndDot,twins,stamp,pin_left,pin_right a _ hr ha,
    Bool.false_eq_true,ite_false,ite_true,neg_l,neg_r,neg_neg,map_add,map_neg,probe]
  abel

end Rose
end Surface
end Plaquette
