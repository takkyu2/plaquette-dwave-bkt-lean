module

public import Plaquette.ToneWeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel

/-! Summing the image error over all transverse frequencies, including the zero mode. -/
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


theorem by_value (f : ℕ → ℝ) :
    (∑ r : Coord n, f r.val) = ∑ j ∈ range (side n), f j := by
  refine sum_bij (fun r _ => r.val) (fun r _ => mem_range.mpr r.val_lt) ?_ ?_ (by intros; rfl)
  · intro r _ s _ h
    exact (ZMod.natCast_zmod_val r).symm.trans (by rw [h,ZMod.natCast_zmod_val])
  intro j hj
  exact ⟨j,mem_univ _,ZMod.val_natCast_of_lt (mem_range.mp hj)⟩

def w (j : ℕ) := ((max 1 j : ℕ):ℝ)⁻¹
def leaf (j : ℕ) := w j - w (j+1)

theorem leaf_zero : leaf 0 = 0 := by simp [leaf,w]

theorem leaf_calc {j : ℕ} (hj : j ≠ 0) : leaf j = 1/((j:ℝ)*(j+1)) := by
  have h : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj
  unfold leaf w
  rw [max_eq_right h,max_eq_right (by omega),Nat.cast_succ]
  field_simp
  ring

theorem leaf_pos (j : ℕ) : 0 ≤ leaf j := by
  by_cases h : j = 0
  · rw [h,leaf_zero]
  rw [leaf_calc h]
  positivity

theorem leaf_sum (n : ℕ) : ∑ r : Coord n, leaf (rad r) ≤ 2 := by
  have h : (∑ r : Coord n, leaf r.val) ≤ 1 := by
    rw [by_value (n:=n) leaf]
    unfold leaf
    rw [sum_range_sub',show w 0 = 1 by simp [w]]
    exact sub_le_self _ (by unfold w;positivity)
  refine le_trans (b := ∑ r : Coord n, (leaf r.val + leaf (-r).val)) ?_ ?_
  · refine sum_le_sum fun r _ => ?_
    have hs : rad r < side n := lt_of_le_of_lt (min_le_left ..) r.val_lt
    rcases short_repr r with he | he
    · rw [show r.val = rad r from (congrArg ZMod.val he).trans (ZMod.val_natCast_of_lt hs)]
      exact le_add_of_nonneg_right (leaf_pos _)
    have he' : -r = (rad r:Coord n) := (congrArg Neg.neg he).trans (neg_neg _)
    rw [show (-r).val = rad r from (congrArg ZMod.val he').trans (ZMod.val_natCast_of_lt hs)]
    exact le_add_of_nonneg_left (leaf_pos _)
  rw [sum_add_distrib]
  have he := Equiv.sum_comp (Equiv.neg (Coord n)) (fun r => leaf r.val)
  change (∑ r : Coord n, leaf (-r).val) = _ at he
  linarith

theorem rad_ne {r : Coord n} (hr : r ≠ 0) : rad r ≠ 0 := by
  intro h
  apply hr
  rcases short_repr r with he|he <;> simpa [h] using he

theorem err_leaf {r : Coord n} (hr : r ≠ 0) :
    |∑ p : Coord n, ((disk (seed (ang r)*e p)).re - 1)| ≤
      4 * side n * leaf (rad r) := by
  have h := rad_ne hr
  have hp : 0 < (rad r:ℝ) := by positivity
  have hh : (1:ℝ) ≤ rad r := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
  exact le_trans (b := 2 * side n / (rad r:ℝ)^2)
    ((le_div_iff₀ (by positivity)).mpr (disk_err hr)) (by
      rw [leaf_calc h]
      field_simp
      linarith)

theorem image_bound (k : ℕ) (r : Coord n) :
    |(∑ p, term (k+1) r p) - (∑ p, term k r p) - side n * tone k r| ≤
      4 * side n * leaf (rad r) := by
  by_cases hr : r = 0
  · subst r
    simp [term,tone,ang,rad,leaf_zero]
  have ht : |tone k r| ≤ 1 := abs_sin_le_one _
  rw [← Finset.sum_sub_distrib]
  simp only [term_diff k r _ hr,← Finset.mul_sum]
  rw [mul_comm (side n:ℝ),← mul_sub,abs_mul]
  have he := err_leaf hr
  rw [sum_sub_distrib,sum_const,card_univ,size,nsmul_eq_mul,mul_one] at he
  exact le_trans (mul_le_of_le_one_left (abs_nonneg _) ht) he

theorem diag_sine (n k : ℕ) :
    |diag n (k+1) - diag n k - (∑ r : Coord n, tone k r)/side n| ≤ 8 / side n := by
  have h := Lpos n
  have he := le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum (s := (univ : Finset (Coord n)))
    (fun r _ => image_bound k r))
  rw [sum_sub_distrib,sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum] at he
  have hv := mul_le_mul_of_nonneg_left (leaf_sum n) (show 0 ≤ 4 * (side n:ℝ) by positivity)
  rw [diag_eq,diag_eq,vol]
  field_simp
  rw [abs_div,abs_of_pos (by positivity : 0 < (side n:ℝ)^2)]
  field_simp
  linarith only [he,hv]

end Diagonal
end Height
end Plaquette
