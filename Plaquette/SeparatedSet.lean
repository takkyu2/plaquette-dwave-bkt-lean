module

public import Plaquette.CoarseExact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Packing number for arbitrary labels. A maximal separated subset also gives a cover, without external centers. -/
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


def packing (j : ℕ) (X : Label n) :=
  X.powerset.filter fun U => Fits (pixel n (spanR j)) U

theorem mem_packing : Y ∈ packing j X ↔ Y ⊆ X ∧ Fits (pixel n (spanR j)) Y := by
  simp [packing]

theorem packed (j : ℕ) (X : Label n) :
    ∃ U ∈ packing j X, ∀ V ∈ packing j X, V.card ≤ U.card :=
  exists_max_image (packing j X) Finset.card ⟨∅,mem_packing.mpr ⟨empty_subset _,by simp [Fits]⟩⟩

def centers (j : ℕ) (X : Label n) := Classical.choose (packed j X)
def tiles (j : ℕ) (X : Label n) := (centers j X).card

theorem centers_in (j : ℕ) (X : Label n) : centers j X ⊆ X :=
  (mem_packing.mp (Classical.choose_spec (packed j X)).1).1

theorem spaced (j : ℕ) (X : Label n) : Fits (pixel n (spanR j)) (centers j X) :=
  (mem_packing.mp (Classical.choose_spec (packed j X)).1).2

theorem tiles_lower (hy : Y ⊆ X) (he : Fits (pixel n (spanR j)) Y) : Y.card ≤ tiles j X :=
  (Classical.choose_spec (packed j X)).2 Y (mem_packing.mpr ⟨hy,he⟩)

theorem tiles_one (j : ℕ) (h : X.Nonempty) : 1 ≤ tiles j X := by
  obtain ⟨x,hx⟩ := h
  simpa using tiles_lower (j:=j) (singleton_subset_iff.mpr hx) (by simp [Fits])

theorem tiles_le (hj : j ≤ k) (he : Y ⊆ X) : tiles k Y ≤ tiles j X :=
  tiles_lower ((centers_in k Y).trans he)
    fun _ hx _ hy e => spaced k Y _ hx _ hy (le_trans e (span_mono hj))

theorem tiles_card (j : ℕ) (X : Label n) : tiles j X ≤ X.card := card_le_card (centers_in ..)

theorem tiles_centers (j : ℕ) (hx : o ∈ X) : Near (centers j X) (spanR j) o := by
  by_contra hh
  have ho : o ∉ centers j X := fun h => hh ⟨o,h,by simp [R_zero]⟩
  have he : Fits (pixel n (spanR j)) (insert o (centers j X)) :=
    (fits_insert ho).mpr ⟨spaced j X,fun y hy e => hh ⟨y,hy,e⟩⟩
  have hc := tiles_lower (insert_subset hx (centers_in j X)) he
  rw [card_insert_of_notMem ho,tiles] at hc
  omega

theorem small_of_tiles (ht : tiles j X ≤ 1) (hx : o ∈ X) : SmallAt j X o := by
  refine ⟨hx,fun z hz => ?_⟩
  by_contra he
  have hv : z ∉ ({o}:Label n) := by
    simp; intro hh; apply he; simp [hh,R_zero]
  have hh : Fits (pixel n (spanR j)) (insert z {o}) := by
    rw [fits_insert hv]
    exact ⟨by simp [Fits],fun y hy => by rw [mem_singleton.mp hy]; exact he⟩
  have hc := (tiles_lower (insert_subset hz (singleton_subset_iff.mpr hx)) hh).trans ht
  rw [card_insert_of_notMem hv,card_singleton] at hc
  omega

end Coarse
end Plaquette
