module

public import Plaquette.ToneLine
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel

/-! Positivity and radial monotonicity of each nonconstant transverse component. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Height
namespace Diagonal
open Matrix Real Filter Topology
open scoped ComplexConjugate
set_option synthInstance.maxSize 4096
variable {n : ℕ}


theorem line_pos {q : Coord n} (hq : q ≠ 0) (a : Coord n) : 0 ≤ line q a := by
  obtain ⟨x,_,hm⟩ := exists_min_image univ (line q) univ_nonempty
  refine le_trans ?_ (hm a (mem_univ _))
  apply nonneg_of_mul_nonneg_right _ (mass_pos hq)
  have he : 0 ≤ (2+mass q)*line q x - line q (x+1) - line q (x-1) := by
    rw [line_eq hq]
    split <;> norm_num
  linarith only [he,hm (x+1) (mem_univ _),hm (x-1) (mem_univ _)]

theorem line_convex {q : Coord n} (hq : q ≠ 0) {a : Coord n} (ha : a ≠ 0) :
    line q a - line q (a-1) ≤ line q (a+1) - line q a := by
  have he := line_eq hq a
  rw [ite_eq_right ha] at he
  linarith only [he,mul_nonneg (mass_pos hq).le (line_pos hq a)]

def slope (q : Coord n) (k : ℕ) := line q ((k:Coord n)+1) - line q k

theorem slope_inc {q : Coord n} (hq : q ≠ 0) {k l : ℕ} (h : k ≤ l) (hl : l < side n) :
    slope q k ≤ slope q l := by
  induction l, h using Nat.le_induction with
  | base => exact le_rfl
  | succ l h ih =>
    have hn : ((l+1:ℕ) : Coord n) ≠ 0 := by
      intro he
      have hh := congrArg ZMod.val he
      rw [ZMod.val_natCast_of_lt hl,ZMod.val_zero] at hh
      omega
    refine (ih (by omega)).trans ?_
    simpa only [slope,Nat.cast_succ,add_sub_cancel_right] using line_convex hq hn

theorem slope_neg {q : Coord n} (hq : q ≠ 0) {k : ℕ} (hk : 2*(k+1) ≤ side n) :
    slope q k ≤ 0 := by
  have hs := slope_inc hq (show k ≤ side n - (k+1) by omega)
    (show side n - (k+1) < side n by omega)
  have he : slope q (side n - (k+1)) = -slope q k := by
    rw [slope,slope,Nat.cast_sub (by omega),ZMod.natCast_self,zero_sub,Nat.cast_succ,
      show -((k:Coord n)+1)+1 = -(k:Coord n) by abel,line_even,line_even,neg_sub]
  rw [he] at hs
  linarith

theorem line_antitone {q : Coord n} (hq : q ≠ 0) {k l : ℕ} (h : k ≤ l) (hl : 2*l ≤ side n) :
    line q l ≤ line q k := by
  induction l, h using Nat.le_induction with
  | base => exact le_rfl
  | succ l h ih =>
    rw [Nat.cast_succ]
    exact (sub_nonpos.mp (slope_neg hq hl)).trans (ih (by omega))

theorem line_bound {q : Coord n} (hq : q ≠ 0) (a : Coord n) :
    (rad a:ℝ) * line q a ≤ (mass q)⁻¹ := by
  have hh : line q a = line q (rad a) := by
    rcases short_repr a with he|he
    · exact congrArg (line q) he
    exact (congrArg (line q) he).trans (line_even ..)
  rw [hh,← line_total]
  have he := by_value (n:=n) (fun j => line q j)
  simp only [ZMod.natCast_zmod_val] at he
  rw [he,← nsmul_eq_mul,← card_range (rad a),← sum_const,card_range]
  refine le_trans (b := ∑ j ∈ range (rad a), line q j) ?_
    (sum_le_sum_of_subset_of_nonneg (range_mono (by have := rad_size a;omega))
      (fun j _ _ => line_pos hq _))
  exact sum_le_sum fun j hj => line_antitone hq (mem_range.mp hj).le (rad_size a)

end Diagonal
end Height
end Plaquette
