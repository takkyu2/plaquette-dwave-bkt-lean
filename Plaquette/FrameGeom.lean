module

public import Plaquette.SquareFrame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Transport of support geometry under the signed coordinate frame. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Coarse
open scoped Classical
open Polymer Test
open Height hiding flat

variable {n j k d : ℕ} {X Y : Label n} {o x y : Site n} {P Q : Packet n}
    {F : Batch n} {i l : Bool} {t : ℝ}


namespace Frame

variable (e : Frame n)

def label := e.site.finsetCongr
def vertex := e.label.prodCongr e.site.optionCongr

theorem pixel_preserve (d : ℕ) : Preserves e.site (pixel n d) := by
  intro x y; simp only [pixel,e.dist]

theorem label_iff (j : ℕ) (X : Label n) : e.label X ∈ labels n j ↔ X ∈ labels n j := by
  rw [mem_labels,mem_labels]
  exact (e.pixel_preserve _).linked X

theorem all_labels (j : ℕ) :
    e.label.finsetCongr (labels n j) = labels n j := by
  ext Y; obtain ⟨X,rfl⟩ := e.label.surjective Y
  rw [pass_mem,e.label_iff]

theorem weight (j : ℕ) (X : Label n) : tiles j (e.label X) = tiles j X := by
  apply le_antisymm
  · obtain ⟨Y,hy⟩ := e.label.surjective (centers j (e.label X))
    have hh := centers_in j (e.label X)
    have ht := spaced j (e.label X)
    rw [← hy] at hh ht
    rw [tiles,← hy,show (e.label Y).card = Y.card from card_map _]
    exact tiles_lower (map_subset_map.mp hh) (((e.pixel_preserve _).fits Y).mp ht)
  change (centers j X).card ≤ _
  rw [← show (e.label (centers j X)).card = (centers j X).card from card_map _]
  exact tiles_lower (map_subset_map.mpr (centers_in j X))
    (((e.pixel_preserve _).fits _).mpr (spaced j X))

theorem point (o : Site n) : e.label {o} = {e.site o} := by
  simp [label]

theorem eligible (j : ℕ) (X : Label n) (o : Site n) :
    valid j (e.label X) (e.site o) ↔ valid j X o := by
  rw [valid,valid,e.weight]
  exact and_congr Iff.rfl (pass_mem ..)

theorem separated (d : ℕ) (X Y : Label n) : Far d (e.label X) (e.label Y) ↔ Far d X Y := by
  simp only [Far,label,pass_all,e.dist]

theorem band_preserve (d : ℕ) : Preserves e.label (band n d) := by
  intro X Y; simp only [band,e.label.injective.eq_iff,e.separated]

end Frame

end Coarse
end Plaquette
