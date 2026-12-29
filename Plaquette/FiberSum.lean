module

public import Plaquette.InflateRate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A localized weighted sum after aggregation can be evaluated on the original choice set. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Coarse
open scoped Classical
open Polymer Test
open Height hiding flat

variable {n j k d a : ℕ} {X Y Z₀ : Label n} {s h M N W b : ℝ}
    {P Q : Packet n} {o : Site n}
variable {α : Type} {G H J : Contact α} {A B C D E U V : Finset α} {x y : α}
    {X₀ Y₀ : α → Label n} {p u : α → Packet n} {w : α → ℂ} {m v : α → ℝ}


variable {c : Label n → ℝ}

theorem sum_press (g : ∀ x ∈ D, X₀ x ∈ labels n k)
    (c : Label n → ℝ) (m : α → ℝ) (o : Site n) :
    ∑ Y ∈ around (labels n k) id a o, c Y * press X₀ m D Y =
      ∑ x ∈ around D X₀ a o, c (X₀ x) * m x := by
  have ht : ∀ x ∈ around D X₀ a o, X₀ x ∈ around (labels n k) id a o :=
    fun x hx => mem_around.mpr ⟨g _ (mem_around.mp hx).1,(mem_around.mp hx).2⟩
  rw [← sum_fiberwise_of_maps_to (g:=X₀) ht]
  refine sum_congr rfl fun Y hy => ?_
  have he : ((around D X₀ a o).filter fun x => X₀ x = Y) = D.filter (fun x => X₀ x = Y) := by
    ext x
    rw [mem_filter,mem_filter,mem_around]
    exact ⟨fun hh => ⟨hh.1.1,hh.2⟩,fun hh => ⟨⟨hh.1,by rw [hh.2]; exact (mem_around.mp hy).2⟩,hh.2⟩⟩
  rw [he,press,mul_sum]
  exact sum_congr rfl fun _ hx => by rw [(mem_filter.mp hx).2]

theorem press_pos (h : ∀ x ∈ D, 0 ≤ m x) (L : α → Label n) (X : Label n) :
    0 ≤ press L m D X :=
  sum_nonneg fun _ hx => h _ (mem_filter.mp hx).1

theorem press_bound (g : ∀ x ∈ D, X₀ x ∈ labels n k) {r : ℝ}
    (h : LocalSum k D X₀ (paidRate k r X₀ m) M) :
    LocalSum k (labels n k) id (paidRate k r id (press X₀ m D)) M := by
  refine ⟨h.base,?_,fun o => ?_⟩
  · intro X _
    change 0 ≤ charge k r X * ∑ x ∈ D with X₀ x = X, m x
    rw [mul_sum]
    refine sum_nonneg fun x hx => ?_
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    rw [← he]
    exact h.nonneg x hx
  unfold paidRate
  simp only [id_eq]
  rw [sum_press g]
  exact h.bound o

theorem zone_root (h : ∀ x ∈ D, Y₀ x ⊆ X₀ x)
    (ha : A ∈ around (zones G D) (region Y₀) a o) :
    A ⊆ D ∧ Linked G A ∧ ∃ x ∈ around D X₀ a o, x ∈ A := by
  obtain ⟨ha,y,hy,he⟩ := mem_around.mp ha
  obtain ⟨hs,hi⟩ := mem_zones.mp ha
  obtain ⟨x,hx,hy⟩ := mem_region.mp hy
  exact ⟨hs,hi,x,mem_around.mpr ⟨hs hx,y,h _ (hs hx) hy,he⟩,hx⟩

variable [DecidableEq α]
theorem budget_pos (h : ∀ x ∈ D, 0 ≤ m x) (ha : A ⊆ D)
    (G : Contact α) (w : α → ℂ) : 0 ≤ budget G D w m A := by
  refine fuse_nonneg (fun U hu V _ => ?_)
  unfold many
  exact ite_nonneg (mul_nonneg (prod_nonneg (fun _ hx => h _ (ha (hu hx))))
    (norm_nonneg _)) le_rfl

end Coarse
end Plaquette
