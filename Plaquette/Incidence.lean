module

public import Plaquette.CenterCount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Double count incidences of source labels with a square, without any translation-invariance assumption. -/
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


def around (D : Finset α) (L : α → Label n) (a : ℕ) (o : Site n) :=
  D.filter fun x => Near (L x) a o

@[simp] theorem mem_around : x ∈ around D X₀ a o ↔ x ∈ D ∧ Near (X₀ x) a o := mem_filter

structure LocalSum (j : ℕ) (D : Finset α) (L : α → Label n) (m : α → ℝ) (M : ℝ) : Prop where
  base : 0 ≤ M
  nonneg : ∀ x ∈ D, 0 ≤ m x
  bound : ∀ o, ∑ x ∈ around D L (spanR j) o, m x ≤ M

theorem LocalSum.shrink (g : LocalSum j D X₀ m M) (he : E ⊆ D) :
    LocalSum j E X₀ m M :=
  ⟨g.base,fun _ hx => g.nonneg _ (he hx),fun o =>
    (sum_le_sum_of_subset_of_nonneg (show around E X₀ (spanR j) o ⊆ around D X₀ (spanR j) o
      from filter_subset_filter _ he) (fun _ hx _ => g.nonneg _ (mem_around.mp hx).1)).trans
        (g.bound o)⟩

theorem LocalSum.count (g : LocalSum j D X₀ m M) (hr : spanR j ≤ side n) (ha : A ⊆ D)
    (hu : ∀ x ∈ A, ∃ y ∈ X₀ x, square y (spanR j) ⊆ X) :
    lengthR j^2 * ∑ x ∈ A, m x ≤ (X.card:ℝ)*M := by
  refine le_trans (b:=∑ x ∈ A, ∑ z ∈ X, if Near (X₀ x) (spanR j) z then m x else 0) ?_ ?_
  · rw [mul_sum]
    refine sum_le_sum fun x hx => ?_
    obtain ⟨y,hy,hs⟩ := hu x hx
    have hp := g.nonneg _ (ha hx)
    refine (mul_le_mul_of_nonneg_right (square_lower y hr) hp).trans ?_
    rw [← sum_filter,← nsmul_eq_mul,← sum_const]
    exact sum_le_sum_of_subset_of_nonneg (fun z hz =>
      mem_filter.mpr ⟨hs hz,y,hy,mem_square.mp hz⟩) (fun _ _ _ => hp)
  rw [sum_comm,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun z _ => ?_
  rw [← sum_filter]
  exact (g.shrink ha).bound z

theorem LocalSum.total (g : LocalSum j D X₀ m M) (hr : spanR j ≤ side n)
    (hd : ∀ x ∈ D, (X₀ x).Nonempty) :
    lengthR j^2 * ∑ x ∈ D, m x ≤ (side n:ℝ)^2*M := by
  have hh := g.count (X:=univ) hr (Subset.refl _) (fun x hx => by
    obtain ⟨y,hy⟩ := hd x hx
    exact ⟨y,hy,subset_univ _⟩)
  rw [card_univ,card_site,Nat.cast_pow] at hh
  exact hh

end Coarse
end Plaquette
