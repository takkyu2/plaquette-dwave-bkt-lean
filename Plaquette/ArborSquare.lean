module

public import Plaquette.ArborBlocks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A square patch and its oriented placement in a larger nonwrapping box. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Arbor
open Filter Topology Harmonic Polymer Seed.Coat Coarse.Choices Veil Angular
open scoped Classical ComplexConjugate
variable {n N M D : ℕ} {a t b c r : ℝ} {F H : Errors n} {A B S T : Part n} {x y z : Site n}
  {j k : Current n} {e f : Bond n} {θ : Bond n → ℝ}


variable {d l i : ℕ}
def marks (d : ℕ) : Finset (Coord d) := (range d).image Nat.cast
def patch (d : ℕ) : Part d := (marks d ×ˢ marks d) ×ˢ univ

theorem mem_marks (x : Coord d) : x ∈ marks d ↔ x.val < d := by
  rw [marks,mem_image]
  constructor
  · rintro ⟨i,hi,rfl⟩
    have hh := mem_range.mp hi
    rwa [ZMod.val_natCast_of_lt (by unfold side;omega)]
  intro h
  exact ⟨x.val,mem_range.mpr h,ZMod.natCast_zmod_val x⟩

theorem marks_card (d : ℕ) : (marks d).card = d := by
  rw [marks,card_image_of_injOn,card_range]
  intro i hi j hj hij
  have ht := congrArg ZMod.val hij
  simp only [mem_coe,mem_range] at hi hj
  rwa [ZMod.val_natCast_of_lt (show i < side d by unfold side;omega),
    ZMod.val_natCast_of_lt (show j < side d by unfold side;omega)] at ht

theorem patch_card (d : ℕ) : (patch d).card = 2*d^2 := by
  rw [patch,card_product,card_product,marks_card,card_univ,Fintype.card_bool,sq,mul_comm]

theorem small_patch {u : Bond d} (h : u ∈ patch d) (b : Bool) :
    (coord b u.1).val < d := by
  simp only [patch,mem_product,mem_marks] at h
  cases b
  · exact h.1.1
  exact h.1.2

theorem patch_inside (d : ℕ) : Interior (patch d) := by
  intro e he i
  have := small_patch he i
  have hne : (coord i e.1).val + 1 ≠ side d := by unfold side;omega
  exact ite_eq_right fun h => hne h.2

def fitCoord (h : i + side d ≤ side n) : Coord d ↪ Coord n where
  toFun x := ↑(i+x.val)
  inj' := by
    intro x y he
    have hx := x.val_lt
    have hy := y.val_lt
    have hh := congrArg ZMod.val he
    change (↑(i+x.val):Coord n).val = (↑(i+y.val):Coord n).val at hh
    rw [ZMod.val_natCast_of_lt (by omega),ZMod.val_natCast_of_lt (by omega)] at hh
    exact ZMod.val_injective (side d) (Nat.add_left_cancel hh)

theorem fit_val (h : i + side d ≤ side n) (x : Coord d) :
    (fitCoord h x).val = i+x.val :=
  ZMod.val_natCast_of_lt (by have := x.val_lt;omega)

theorem fit_next (h : i + side d ≤ side n) (x : Coord d) (hx : x.val < d) :
    fitCoord h (x+1) = fitCoord h x + 1 := by
  change (↑(i+(x+1).val):Coord n) = ↑(i+x.val)+1
  rw [plus_one_val,ite_eq_right (by unfold side;omega),← add_assoc,Nat.cast_add,Nat.cast_one]

end Arbor
end Plaquette
