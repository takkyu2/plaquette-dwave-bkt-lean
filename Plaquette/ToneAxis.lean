module

public import Plaquette.ToneShift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel

/-! The voltage changes by at most two along a transverse displacement of at most the axial radius. -/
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


theorem fee_both (n k : ℕ) : ∑ r : Coord n, fee n k (rad r) ≤ 2 * side n := by
  have h := fee_sum n k
  refine le_trans (b := ∑ r : Coord n, (fee n k r.val + fee n k (-r).val)) ?_ ?_
  · refine sum_le_sum fun r _ => ?_
    have hs : rad r < side n := lt_of_le_of_lt (min_le_left ..) r.val_lt
    rcases short_repr r with he | he
    · rw [show r.val = rad r from (congrArg ZMod.val he).trans (ZMod.val_natCast_of_lt hs)]
      exact le_add_of_nonneg_right (fee_pos n k _)
    have he' : -r = (rad r:Coord n) := (congrArg Neg.neg he).trans (neg_neg _)
    rw [show (-r).val = rad r from (congrArg ZMod.val he').trans (ZMod.val_natCast_of_lt hs)]
    exact le_add_of_nonneg_left (fee_pos n k _)
  rw [sum_add_distrib]
  have he := Equiv.sum_comp (Equiv.neg (Coord n)) (fun r => fee n k r.val)
  change (∑ r : Coord n, fee n k (-r).val) = _ at he
  linarith


theorem transverse (a b : Coord n) (hb : rad b ≤ rad a) :
    0 ≤ pole 0 (a,0) - pole 0 (a,b) ∧ pole 0 (a,0) - pole 0 (a,b) ≤ 2 := by
  by_cases ha : rad a = 0
  · have h : b = 0 := by
      by_contra hh
      exact rad_ne hh (by omega)
    simp [h]
  have h : pole 0 (a,0) - pole 0 (a,b) = (∑ q, shiftCost a b q) / side n := by
    rw [pole_line,pole_line,← sub_div,← Finset.sum_sub_distrib]
    simp [shiftCost,mul_sub]
  rw [h]
  refine ⟨div_nonneg (sum_nonneg (fun q _ => shift_pos a b q)) (Lpos n).le,?_⟩
  exact (div_le_iff₀ (Lpos n)).mpr
    ((sum_le_sum fun q _ => shift_fee hb ha q).trans (fee_both n _))

theorem diag_pair (a : Coord n) : diag n (rad a) = resistance (a,a) 0 := by
  rw [diag,resistance_eq,resistance_eq,sub_zero,sub_zero]
  have h : pole 0 (a,a) = pole (0:Site n) ((rad a:Coord n),(rad a:Coord n)) := by
    rcases short_repr a with he|he
    · exact congrArg (fun z => pole 0 (z,z)) he
    exact (congrArg (fun z => pole 0 (z,z)) he).trans (reversal ((rad a:Coord n),(rad a:Coord n)))
  rw [h]

theorem axial (a b : Coord n) (hb : rad b ≤ rad a) :
    |resistance (a,b) 0 - diag n (rad a)| ≤ 4 := by
  rw [diag_pair,resistance_eq,resistance_eq,sub_zero,sub_zero]
  have h := transverse a b hb
  have g := transverse a a le_rfl
  rw [abs_le]
  constructor <;> linarith only [h.1,h.2,g.1,g.2]

theorem compare_diag (x : Site n) :
    |resistance x 0 - diag n (R x)| ≤ 4 := by
  obtain ⟨a,b⟩ := x
  change |resistance (a,b) 0 - diag n (max (rad a) (rad b))| ≤ 4
  rcases le_total (rad b) (rad a) with h|h
  · rw [max_eq_left h]
    exact axial a b h
  have he : resistance (a,b) 0 = resistance (b,a) 0 := by
    rw [resistance_eq,resistance_eq,sub_zero,sub_zero,← pole_swap (a,b)]
    rfl
  rw [max_eq_right h,he]
  exact axial b a h

end Diagonal

theorem resistance_log {n : ℕ} (x y : Site n) :
    |resistance x y - Real.log (1+(R (x-y):ℝ))/Real.pi| ≤ 10 := by
  rw [show resistance x y = resistance (x-y) 0 by rw [resistance_eq,resistance_eq,sub_zero]]
  refine (abs_sub_le _ (Diagonal.diag n (R (x-y))) _).trans ?_
  exact (add_le_add (Diagonal.compare_diag (x-y))
    (Diagonal.diag_log (R_size (x-y)))).trans (by norm_num)

end Height
end Plaquette
