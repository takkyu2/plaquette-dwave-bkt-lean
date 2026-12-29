module

public import Plaquette.JetLead
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel

/-! A signed coordinate chart around a label root. Only the interior of the chart is used in affine tests. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Height
open Tensor

variable {n : ℕ}


def nearInt (x : Coord n) : ℤ :=
  if 2*x.val ≤ side n then (x.val:ℤ) else (x.val:ℤ) - (side n:ℤ)

theorem nearInt_step (x : Coord n) (h : 2*(rad x+1) < side n) :
    nearInt (x+1) = nearInt x+1 := by
  have hv := x.val_lt
  unfold nearInt
  rw [plus_one_val]
  unfold rad at h
  split_ifs <;> omega

theorem nearInt_back (x : Coord n) (h : 2*(rad x+2) < side n) :
    nearInt (x-1) = nearInt x-1 := by
  have he := (rad_step (x-1)).2
  rw [sub_add_cancel] at he
  have hi := nearInt_step (x-1) (by omega)
  rw [sub_add_cancel] at hi
  omega

theorem nearInt_size (x : Coord n) : (nearInt x).natAbs = rad x := by
  have hv := x.val_lt
  unfold nearInt rad
  split <;> omega

theorem nearInt_point (x : Coord n) : (nearInt x : Coord n) = x := by
  unfold nearInt
  split
  · rw [Int.cast_natCast,ZMod.natCast_zmod_val]
  rw [Int.cast_sub,Int.cast_natCast,Int.cast_natCast,ZMod.natCast_self,
    ZMod.natCast_zmod_val,sub_zero]

def coordinate (o : Site n) (i : Bool) : Face n := fun x => -(nearInt (coord i (x-o)) : ℝ)

theorem coord_minus (i a : Bool) (x : Site n) :
    coord i (x-step a) = coord i x - if a = i then 1 else 0 := by
  rw [← coord_step]
  cases i <;> rfl

theorem coord_diff (i a : Bool) (x o : Site n) (h : 2*(R (x-o)+2) < side n) :
    coordinate o i (x-step a) - coordinate o i x = if a = i then 1 else 0 := by
  have hh := R_low i (x-o)
  rw [coordinate,coordinate,show x-step a-o=x-o-step a by abel,coord_minus]
  split
  · rw [nearInt_back _ (by omega)]
    push_cast; ring
  rw [sub_zero,sub_self]

theorem backward_radius (x o : Site n) (i : Bool) : R (x-step i-o) ≤ R (x-o) + 1 := by
  have h := (R_step (x-step i-o) i).2
  rw [show x-step i-o+step i=x-o by abel] at h
  exact h

theorem first_affine (o x : Site n) (i a : Bool) (h : 2*(R (x-o)+2) < side n) :
    (along n a *ᵥ dot x) ⬝ᵥ coordinate o i = if a = i then 1 else 0 := by
  rw [dot_along,sub_dotProduct,dot_eq,dot_eq,coord_diff _ _ _ _ h]

theorem second_affine (o x : Site n) (i a b : Bool) (h : 2*(R (x-o)+3) < side n) :
    (along n a *ᵥ (along n b *ᵥ dot x)) ⬝ᵥ coordinate o i = 0 := by
  have hh := backward_radius x o b
  rw [dot_along,mulVec_sub,sub_dotProduct,first_affine _ _ _ a (by omega),
    first_affine _ _ _ a (by omega),sub_self]

end Height
end Plaquette
