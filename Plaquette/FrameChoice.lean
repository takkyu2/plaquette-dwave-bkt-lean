module

public import Plaquette.FrameGeom
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Transport of original and destination labels and of the supports of grouped choices. -/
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

theorem slot_iff (j : ℕ) (v : Slot n) : e.vertex v ∈ slots n j ↔ v ∈ slots n j := by
  simp only [mem_slots]
  exact e.label_iff j v.1

theorem all_slots (j : ℕ) : e.vertex.finsetCongr (slots n j) = slots n j := by
  ext v; obtain ⟨x,rfl⟩ := e.vertex.surjective v
  rw [pass_mem,e.slot_iff]

theorem from_home (v : Slot n) : home (e.vertex v) = e.label (home v) := rfl

theorem to_place (j : ℕ) (v : Slot n) :
    place j (e.vertex v) = e.label (place j v) := by
  obtain ⟨X,_|o⟩ := v
  · rfl
  change (if valid j (e.label X) (e.site o) then {e.site o} else e.label X) =
    e.label (if valid j X o then {o} else X)
  simp only [e.eligible,apply_ite e.label,e.point]

theorem region_place (j : ℕ) (A : Finset (Slot n)) :
    region (place j) (e.vertex.finsetCongr A) = e.label (region (place j) A) := by
  ext x; obtain ⟨y,rfl⟩ := e.site.surjective x
  simp only [mem_region,pass_some,e.to_place,label,pass_mem]

theorem preserves_home (d : ℕ) : Preserves e.vertex (graph d home) := by
  intro x y
  exact e.band_preserve d (home x) (home y)

theorem preserves_place (j d : ℕ) : Preserves e.vertex (graph d (place j)) := by
  intro x y
  change (band n d).hit (place j (e.vertex x)) (place j (e.vertex y)) ↔ _
  rw [e.to_place,e.to_place]
  exact e.band_preserve d _ _

end Frame

end Coarse
end Plaquette
