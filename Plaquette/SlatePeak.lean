module

public import Plaquette.Slate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! A comparison principle on a truncated integer sector. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Height
namespace Slate
open Real Filter Topology
set_option synthInstance.maxSize 4096
variable {n : ℕ} {x y : ℝ}


def lap4 (f : ℤ → ℤ → ℝ) (a b : ℤ) :=
  4*f a b - f (a+1) b - f (a-1) b - f a (b+1) - f a (b-1)

theorem sector {f : ℤ → ℤ → ℝ} {m : ℤ}
    (edge : ∀ a b, 16 ≤ a → a ≤ m → |b| ≤ a → a = 16 ∨ a = m ∨ |b| = a → f a b ≤ 0)
    (inner : ∀ a b, 16 < a → a < m → |b| < a → lap4 f a b < 0)
    {a b : ℤ} (ha : 16 ≤ a) (hm : a ≤ m) (hb : |b| ≤ a) : f a b ≤ 0 := by
  let S := ((Icc 16 m) ×ˢ (Icc (-m) m)).filter (fun p => |p.2| ≤ p.1)
  have mem (u v : ℤ) : (u,v) ∈ S ↔ 16 ≤ u ∧ u ≤ m ∧ |v| ≤ u := by
    simp only [S,mem_filter,mem_product,mem_Icc,abs_le]
    omega
  have h := (mem a b).mpr ⟨ha,hm,hb⟩
  obtain ⟨⟨u,v⟩,hp,ht⟩ := exists_max_image S (fun p => f p.1 p.2) ⟨(a,b),h⟩
  obtain ⟨hl,hr,hd⟩ := (mem u v).mp hp
  refine le_trans (ht (a,b) h) ?_
  by_cases hwall : u = 16 ∨ u = m ∨ |v| = u
  · exact edge u v hl hr hd hwall
  have hi : 16 < u ∧ u < m ∧ |v| < u := by omega
  have hv := abs_lt.mp hi.2.2
  have he (i j : ℤ) (hu : 16 ≤ i) (hm : i ≤ m) (hw : -i ≤ j ∧ j ≤ i) : f i j ≤ f u v :=
    ht (i,j) ((mem i j).mpr ⟨hu,hm,abs_le.mpr hw⟩)
  have ht := inner u v hi.1 hi.2.1 hi.2.2
  unfold lap4 at ht
  linarith only [ht,he (u+1) v (by omega) (by omega) (by omega),
    he (u-1) v (by omega) (by omega) (by omega),he u (v+1) hl hr (by omega),
    he u (v-1) hl hr (by omega)]

theorem lap_abs (f : ℤ → ℤ → ℝ) (a b : ℤ) :
    lap4 (fun i j => |f i j|) a b ≤ |lap4 f a b| := by
  simp only [lap4]
  rcases le_total 0 (f a b) with h|h
  · rw [abs_of_nonneg h]
    apply le_trans _ (le_abs_self _)
    linarith only [le_abs_self (f (a+1) b),le_abs_self (f (a-1) b),
      le_abs_self (f a (b+1)),le_abs_self (f a (b-1))]
  rw [abs_of_nonpos h]
  apply le_trans _ (neg_le_abs _)
  linarith only [neg_le_abs (f (a+1) b),neg_le_abs (f (a-1) b),
    neg_le_abs (f a (b+1)),neg_le_abs (f a (b-1))]

end Slate
end Height
end Plaquette
