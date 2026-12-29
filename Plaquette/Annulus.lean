module

public import Plaquette.Shell
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! Counting sites at a prescribed periodic sup distance, including points at a cut. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace PairScale
open Filter Topology Matrix
set_option synthInstance.maxSize 4096
variable {n k : ℕ} {a t : ℝ}

def face (n k : ℕ) : Finset (Coord n) := {(k:Coord n), ((side n - k : ℕ):Coord n)}

theorem face_card (n k : ℕ) : (face n k).card ≤ 2 :=
  (card_insert_le ..).trans (by simp)

theorem on_face {z : Coord n} (h : rad z = k) : z ∈ face n k := by
  have hv := z.val_lt
  have hf : z.val = k ∨ z.val = side n - k := by unfold rad at h;omega
  rcases hf with h | h
  · exact mem_insert.mpr (Or.inl (by rw [← h,ZMod.natCast_zmod_val]))
  · exact mem_insert.mpr (Or.inr (mem_singleton.mpr (by rw [← h,ZMod.natCast_zmod_val])))

def layer (n k : ℕ) := univ.filter fun x : Site n => R x = k

theorem layer_card (n k : ℕ) : (layer n k).card ≤ 8*(k+1) := by
  have hs : layer n k ⊆ (face n k ×ˢ band n k) ∪ (band n k ×ˢ face n k) := by
    intro z hz
    have h : max (rad z.1) (rad z.2) = k := (mem_filter.mp hz).2
    have hx : z.1 ∈ band n k := mem_filter.mpr ⟨mem_univ _,(le_max_left ..).trans_eq h⟩
    have hy : z.2 ∈ band n k := mem_filter.mpr ⟨mem_univ _,(le_max_right ..).trans_eq h⟩
    rcases max_choice (rad z.1) (rad z.2) with he | he
    · exact mem_union_left _ (mem_product.mpr ⟨on_face (he.symm.trans h),hy⟩)
    · exact mem_union_right _ (mem_product.mpr ⟨hx,on_face (he.symm.trans h)⟩)
  refine ((card_le_card hs).trans (card_union_le ..)).trans ?_
  rw [card_product,card_product]
  refine (Nat.add_le_add (Nat.mul_le_mul (face_card n k) (band_card n k))
    (Nat.mul_le_mul (band_card n k) (face_card n k))).trans ?_
  omega

theorem inside (x : Site n) : R x < side n :=
  max_lt (lt_of_le_of_lt (min_le_left ..) x.1.val_lt) (lt_of_le_of_lt (min_le_left ..) x.2.val_lt)

theorem shells (n : ℕ) (f : ℕ → ℝ) :
    ∑ x : Site n, f (R x) = ∑ k ∈ range (side n), ((layer n k).card:ℝ)*f k := by
  calc
    _ = ∑ x : Site n, ∑ k ∈ range (side n), if R x = k then f k else 0 := by
      exact sum_congr rfl fun x _ => by rw [sum_ite_eq,ite_eq_left (mem_range.mpr (inside x))]
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun k _ => by rw [← sum_filter,sum_const,nsmul_eq_mul];rfl

theorem shell_sum (n : ℕ) (f : ℕ → ℝ) (hf : ∀ k, 0 ≤ f k) :
    ∑ x : Site n, f (R x) ≤ ∑ k ∈ range (side n), 8*((k:ℝ)+1)*f k := by
  rw [shells]
  exact sum_le_sum fun k _ => mul_le_mul_of_nonneg_right
    (by exact_mod_cast layer_card n k) (hf _)

end PairScale
end Plaquette
