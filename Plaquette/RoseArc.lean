module

public import Plaquette.RoseBlock
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Summing along a half turn, without multiplicities. -/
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

variable {φ : Form I} {U : S → Planes I d} {B w : ℝ}


def arc (i : Cycle d) : Finset (Cycle d) :=
  (range (d+1)).image fun k : ℕ => i+(k : Cycle d)

theorem arc_sum (i : Cycle d) {G : Type} [AddCommMonoid G] (f : Cycle d → G) :
    ∑ j ∈ arc i, f j = ∑ k ∈ range (d+1), f (i+k) := by
  refine sum_image ?_
  intro x hx y hy hxy
  have hxy' : (x : Cycle d) = (y : Cycle d) := add_left_cancel hxy
  have hx' := mem_range.mp hx
  have hy' := mem_range.mp hy
  have he := congrArg ZMod.val hxy'
  rwa [ZMod.val_natCast_of_lt (by omega),ZMod.val_natCast_of_lt (by omega)] at he

omit [Fintype S] in
theorem long_arc (U : S → Planes I d) (i : Cycle d) :
    -across U i - across U i =
      ((∑ j ∈ arc (i+half d), near U j) - (∑ j ∈ arc i, near U j)) +
      (∑ j ∈ arc i, fault U j) := by
  have he (k : ℕ) :
      across U (i+((k+1:ℕ):Cycle d)) - across U (i+k) =
        near U (i+half d+k) - near U (i+k) + fault U (i+k) := by
    funext s
    simp only [Nat.cast_add,Nat.cast_one,← add_assoc,Pi.sub_apply,Pi.add_apply,across,
      near,fault,different,add_right_comm i (k : Cycle d) (half d)]
  rw [arc_sum,arc_sum,arc_sum,← sum_sub_distrib,← sum_add_distrib]
  have ha := sum_range_sub (fun k : ℕ => across U (i+k)) (d+1)
  simp only [he,Nat.cast_zero,add_zero] at ha
  rw [ha]
  change -across U i - across U i = across U (i+half d) - across U i
  funext s
  simp only [Pi.sub_apply,Pi.neg_apply,across,span_half]

end Rose
end Surface
end Plaquette
