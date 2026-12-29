module

public import Plaquette.Alloc
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Products and disjoint unions of integer boxes are used for every cutoff. No factor coming from inactive bonds occurs. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Seed
open scoped Classical
open Matrix Finset Test Polymer Coarse
open Height hiding flat
variable {n j k : ℕ} {X Y : Label n} {o x y : Site n} {s h b p q r : ℝ}
    {I J : Flow n} {ψ φ : Face n} {m : Site n → ℤ}

namespace Coat
open Pool Coarse.Choices Harmonic Filter Topology
variable {a z t l d ε : ℝ} {i N M : ℕ} {w : Winding} {π₀ : Picture n}

variable {α : Type} [Fintype α] [DecidableEq α] {A B : Finset α} {u v : α → ℤ}

theorem add_mem (h : Disjoint A B) (hu : u ∈ box A N) (hv : v ∈ box B N) :
    u+v ∈ box (A∪B) N := by
  obtain ⟨h₁,h₂⟩ := mem_box.mp hu
  obtain ⟨h₃,h₄⟩ := mem_box.mp hv
  refine mem_box.mpr ⟨fun x hx => ?_,fun x => ?_⟩
  · simp [h₁ x (fun hy => hx (mem_union_left B hy)),h₃ x (fun hy => hx (mem_union_right A hy))]
  by_cases hx : x ∈ A
  · simp [h₃ x (disjoint_left.mp h hx),h₂]
  simp [h₁ x hx,h₄]

theorem box_sum {R : Type} [AddCommMonoid R] (h : Disjoint A B) (N : ℕ)
    (F : (α → ℤ) → R) :
    ∑ r ∈ box (A∪B) N, F r = ∑ u ∈ box A N, ∑ v ∈ box B N, F (u+v) := by
  symm
  rw [← sum_product']
  refine sum_bij' (fun p _ => p.1+p.2) (fun r _ => (cut A r,cut B r)) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro p hp
    exact add_mem h (mem_product.mp hp).1 (mem_product.mp hp).2
  · intro r hr
    exact mem_product.mpr ⟨cut_box _ _ hr,cut_box _ _ hr⟩
  · rintro ⟨u,v⟩ hp
    obtain ⟨hu,hv⟩ := mem_product.mp hp
    exact Prod.ext (cut_pair h (mem_box.mp hu).1 (mem_box.mp hv).1).1
      (cut_pair h (mem_box.mp hu).1 (mem_box.mp hv).1).2
  exact fun _ hr => cut_union h (mem_box.mp hr).1

theorem box_prod {R : Type} [CommSemiring R] (A : Finset α) (N : ℕ)
    (F : α → ℤ → R) :
    (∑ v ∈ box A N, ∏ e ∈ A, F e (v e)) =
      ∏ e ∈ A, ∑ k ∈ Theta.band N, F e k := by
  let G (e : α) (k : ℤ) := if e ∈ A then F e k else 1
  have hg (v : α → ℤ) : ∏ e ∈ A, F e (v e) = ∏ e, G e (v e) := by
    simp [G]
  simp_rw [hg]
  rw [box,← prod_univ_sum]
  rw [← prod_subset (subset_univ A) (by intro x _ hx; simp [hx,G])]
  exact prod_congr rfl fun x hx => by simp [G,hx]

end Coat

end Seed
end Plaquette
