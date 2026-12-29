module

public import Plaquette.AxisSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Transport of the connected subsets and independent subsets under a graph symmetry. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Polymer
open scoped Classical

variable {α : Type} {σ : Equiv.Perm α} {G H : Contact α} {A B D E : Finset α} {x y : α}
    {R : Type} [CommRing R] {τ : R →+* R} {u : α → R}
    {ε : ℂ →+* ℂ} {w : α → ℂ}


@[simp] theorem pass_mem (σ : Equiv.Perm α) (x : α) (A : Finset α) :
    σ x ∈ σ.finsetCongr A ↔ x ∈ A := mem_map' _

theorem pass_set (σ : Equiv.Perm α) (A : Finset α) :
    (σ.finsetCongr A).powerset = σ.finsetCongr.finsetCongr A.powerset := by
  ext Y
  obtain ⟨X,rfl⟩ := σ.finsetCongr.surjective Y
  rw [pass_mem,mem_powerset,mem_powerset]
  exact map_subset_map

theorem pass_sum {T : Type} [AddCommMonoid T] (σ : Equiv.Perm α) (A : Finset α) (f : α → T) :
    ∑ x ∈ σ.finsetCongr A, f x = ∑ x ∈ A, f (σ x) := sum_map ..

theorem pass_prod {T : Type} [CommMonoid T] (σ : Equiv.Perm α) (A : Finset α) (f : α → T) :
    ∏ x ∈ σ.finsetCongr A, f x = ∏ x ∈ A, f (σ x) := prod_map ..


theorem pass_all (σ : Equiv.Perm α) (A : Finset α) (P : α → Prop) :
    (∀ x ∈ σ.finsetCongr A, P x) ↔ ∀ x ∈ A, P (σ x) := by
  constructor
  · exact fun h x hx => h _ ((pass_mem σ _ _).mpr hx)
  intro h y hy
  obtain ⟨x,rfl⟩ := σ.surjective y
  exact h _ ((pass_mem σ _ _).mp hy)

theorem pass_some (σ : Equiv.Perm α) (A : Finset α) (P : α → Prop) :
    (∃ x ∈ σ.finsetCongr A, P x) ↔ ∃ x ∈ A, P (σ x) := by
  constructor
  · rintro ⟨y,hy,h⟩
    obtain ⟨x,rfl⟩ := σ.surjective y
    exact ⟨_,(pass_mem σ _ _).mp hy,h⟩
  exact fun ⟨x,hx,h⟩ => ⟨_,(pass_mem σ _ _).mpr hx,h⟩

def Preserves (σ : Equiv.Perm α) (G : Contact α) :=
  ∀ x y, G.hit (σ x) (σ y) ↔ G.hit x y

variable (g : Preserves σ G)
include g

theorem Preserves.fits (A : Finset α) :
    Fits G (σ.finsetCongr A) ↔ Fits G A := by
  unfold Preserves at g
  simp only [Fits,pass_all,g,σ.injective.eq_iff]

theorem Preserves.link (A : Finset α) :
    Link G (σ.finsetCongr A) (σ x) (σ y) ↔ Link G A x y := by
  constructor
  · have hh {u v} (h : Link G (σ.finsetCongr A) u v) : Link G A (σ.symm u) (σ.symm v) := by
      induction h with
      | step hx hy he =>
        exact .step ((pass_mem σ _ _).mp (by simpa using hx)) ((pass_mem σ _ _).mp (by simpa using hy)) ((g _ _).mp (by simpa using he))
      | join _ _ a b => exact a.join b
    exact fun h => by simpa using hh h
  intro h
  induction h with
  | step hx hy he => exact .step ((pass_mem σ _ _).mpr hx) ((pass_mem σ _ _).mpr hy) ((g _ _).mpr he)
  | join _ _ a b => exact a.join b

theorem Preserves.linked (A : Finset α) :
    Linked G (σ.finsetCongr A) ↔ Linked G A := by
  unfold Linked
  rw [show (σ.finsetCongr A).Nonempty ↔ A.Nonempty from map_nonempty]
  simp only [pass_all,g.link]

theorem Preserves.zones (D : Finset α) :
    Polymer.zones G (σ.finsetCongr D) = σ.finsetCongr.finsetCongr (Polymer.zones G D) := by
  ext A
  obtain ⟨X,rfl⟩ := σ.finsetCongr.surjective A
  rw [pass_mem,mem_zones,mem_zones,g.linked]
  exact and_congr map_subset_map Iff.rfl

end Polymer
end Plaquette
