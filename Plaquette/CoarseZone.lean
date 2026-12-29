module

public import Plaquette.PressFirst
public import Plaquette.MoveMode
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Contacts of labels, induced contacts on a finite choice set and unions of labels. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Coarse
open scoped Classical
open Polymer Height Test

variable {n j k d a : ℕ} {X Y Z₀ : Label n} {s h M N W b : ℝ}
    {P Q : Packet n} {o : Site n}
variable {α : Type} {G H J : Contact α} {A B C D E U V : Finset α} {x y : α}
    {X₀ Y₀ : α → Label n} {p u : α → Packet n} {w : α → ℂ} {m v : α → ℝ}


def band (n d : ℕ) : Contact (Label n) where
  hit X Y := X=Y ∨ ¬Far d X Y
  self _ := Or.inl rfl
  symm h := h.elim (fun he => Or.inl he.symm) (fun hn => Or.inr fun h => hn h.symm)

def graph (d : ℕ) (L : α → Label n) : Contact α where
  hit x y := (band n d).hit (L x) (L y)
  self _ := (band n d).self _
  symm h := (band n d).symm h

def region (L : α → Label n) (A : Finset α) := A.biUnion L

@[simp] theorem mem_region {z : Site n} : z ∈ region X₀ A ↔ ∃ x ∈ A, z ∈ X₀ x := mem_biUnion

@[simp] theorem region_empty (L : α → Label n) : region L ∅ = ∅ := by simp [region]

@[simp] theorem region_one (L : α → Label n) (x : α) : region L {x} = L x := by simp [region]

theorem into_region (L : α → Label n) (hx : x ∈ A) : L x ⊆ region L A :=
  fun _ hu => mem_region.mpr ⟨x,hx,hu⟩

theorem region_le (L : α → Label n) (ha : A ⊆ B) :
    region L A ⊆ region L B := by
  intro z hz
  obtain ⟨x,hx,hz⟩ := mem_region.mp hz
  exact into_region L (ha hx) hz

theorem region_sub (ha : ∀ x ∈ A, X₀ x ⊆ Y₀ x) : region X₀ A ⊆ region Y₀ A := by
  intro z hz
  obtain ⟨x,hx,hz⟩ := mem_region.mp hz
  exact into_region Y₀ hx (ha x hx hz)

theorem region_some (ha : A.Nonempty) (h : ∀ x ∈ A, (X₀ x).Nonempty) :
    (region X₀ A).Nonempty := by
  obtain ⟨x,hx⟩ := ha
  exact (h x hx).mono (into_region _ hx)

theorem far_parts (ha : ∀ x ∈ A, ∀ y ∈ B, Far d (X₀ x) (Y₀ y)) :
    Far d (region X₀ A) (region Y₀ B) := by
  intro z hz w hw
  obtain ⟨x,hx,hz⟩ := mem_region.mp hz
  obtain ⟨y,hy,hw⟩ := mem_region.mp hw
  exact ha x hx y hy z hz w hw

theorem far_sub (h : Far d X Y) {U V : Label n} (hu : U ⊆ X) (hv : V ⊆ Y) :
    Far d U V := fun _ hx _ hy => h _ (hu hx) _ (hv hy)

theorem band_iff (h : X.Nonempty) : (band n d).hit X Y ↔ ¬Far d X Y := by
  refine ⟨fun e hf => ?_,Or.inr⟩
  rcases e with rfl|he
  · obtain ⟨x,hx⟩ := h
    have he := hf x hx x hx
    simp [R_zero] at he
  exact he hf

theorem apart_region (h : Apart (graph d X₀) A B) :
    Far d (region X₀ A) (region X₀ B) :=
  far_parts fun x hx y hy => Classical.byContradiction fun e => h x hx y hy (Or.inr e)

end Coarse
end Plaquette
