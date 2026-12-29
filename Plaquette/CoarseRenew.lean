module

public import Plaquette.CoarseInput
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Bound powers of surviving inputs. Non-isolated terms are integrated jointly and retain their old supports. -/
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


variable [DecidableEq α] {F : Finset α → Packet n}

theorem region_union (L : α → Label n) (A B : Finset α) :
    region L (A∪B) = region L A ∪ region L B := by
  ext t
  simp only [mem_region,mem_union]
  grind

theorem renew_good (hf : ∀ U ⊆ D, Good s h k (region Y₀ U) (F U) (flat m U))
    (hu : ∀ x ∈ D, Good s h k (Y₀ x) (u x) (m x))
    (he : ∀ x ∈ D, ∀ y ∈ D, ¬G.hit x y → Far (apart k) (Y₀ x) (Y₀ y))
    (ha : A ⊆ D) :
    Good s h k (region Y₀ A) (renew G F u A) (flat m A) := by
  have hs := (solo_sub G A).trans ha
  have hr := (rest_sub G A).trans ha
  have hv := solo_rest G A
  have hp := Good.prod (A:=solo G A) (fun _ hx => hu _ (hs hx))
    (fun x hx y hy hn => he _ (hs hx) _ (hs hy) fun e => hn (fits_solo _ _ _ hx _ hy e))
  have ht := hp.mult (hf _ hr) (far_parts fun x hx y hy =>
    he _ (hs hx) _ (hr hy) (hv _ hx _ hy))
  have hh : solo G A ∪ rest G A = A := union_sdiff_of_subset (solo_sub ..)
  rw [← region_union,hh,flat,flat,← prod_union hv.disjoint,hh] at ht
  exact ht

end Coarse
end Plaquette
