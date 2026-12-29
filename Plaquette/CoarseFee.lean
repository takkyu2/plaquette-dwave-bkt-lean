module

public import Plaquette.ZoneClash
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A charge bound together with its geometric support. -/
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


structure Good (s h : ℝ) (j : ℕ) (X : Label n) (P : Packet n) (M : ℝ) : Prop where
  on : On X (margin j+2) P
  cost : Test.Bound s h j X P M

theorem Good.zero (s h : ℝ) (j : ℕ) (X : Label n) : Good s h j X 0 0 :=
  ⟨.zero ..,.zero ..⟩
theorem Good.unit (s h : ℝ) (j : ℕ) (X : Label n) : Good s h j X 1 1 :=
  ⟨.unit ..,.unit ..⟩

theorem Good.mono (g : Good s h j X P M) (he : M ≤ N) : Good s h j X P N :=
  ⟨g.on,g.cost.mono he⟩
theorem Good.larger (g : Good s h j X P M) (he : X ⊆ Y) : Good s h j Y P M :=
  ⟨g.on.mono he le_rfl,g.cost.enlarge he⟩

theorem Good.add (g : Good s h j X P M) (k : Good s h j X Q N) :
    Good s h j X (P+Q) (M+N) := ⟨g.on.add k.on,g.cost.add k.cost⟩
theorem Good.scale (g : Good s h j X P M) (c : ℂ) :
    Good s h j X (c • P) (‖c‖*M) := ⟨g.on.scale c,g.cost.scale c⟩

theorem Good.mult (g : Good s h j X P M) (k : Good s h j Y Q N)
    (hf : Far (apart j) X Y) : Good s h j (X∪Y) (P*Q) (M*N) :=
  ⟨(g.on.mono subset_union_left le_rfl).mul (k.on.mono subset_union_right le_rfl),
    g.cost.mul k.cost hf⟩

theorem Good.sum {P : α → Packet n} (g : ∀ x ∈ A, Good s h j X (P x) (m x)) :
    Good s h j X (∑ x ∈ A, P x) (∑ x ∈ A, m x) := by
  induction A using Finset.induction_on with
  | empty => simpa using Good.zero s h j X
  | @insert x A hx ih =>
    rw [sum_insert hx,sum_insert hx]
    exact (g _ (mem_insert_self ..)).add (ih fun _ he => g _ (mem_insert_of_mem he))

theorem Good.prod (g : ∀ x ∈ A, Good s h j (X₀ x) (p x) (m x))
    (he : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → Far (apart j) (X₀ x) (X₀ y)) :
    Good s h j (region X₀ A) (∏ x ∈ A, p x) (flat m A) := by
  induction A using Finset.induction_on with
  | empty => simpa [flat] using Good.unit s h j (∅:Label n)
  | @insert x A hx ih =>
    have hi := mem_insert_self x A
    have hu : ∀ z ∈ A, z ∈ insert x A := fun _ hz => mem_insert_of_mem hz
    have hk := ih (fun z hz => g z (hu z hz))
      (fun _ ha _ hb => he _ (hu _ ha) _ (hu _ hb))
    have hf : Far (apart j) (X₀ x) (region X₀ A) := by
      intro a ha b hb
      obtain ⟨y,hy,hb⟩ := mem_region.mp hb
      exact he x hi y (hu y hy) (fun e => hx (e ▸ hy)) _ ha _ hb
    rw [show region X₀ (insert x A) = X₀ x ∪ region X₀ A by simp [region],
      prod_insert hx,flat,prod_insert hx]
    exact (g x hi).mult hk hf

theorem Good.heat (g : Good s h j X P M) (hj : j ≤ k) :
    Good s h k X (evolve (part n j k) P) M := by
  refine ⟨(g.on.diagonal _).mono (Subset.refl _) ?_,g.cost.evolve hj⟩
  have := span_mono hj
  unfold margin
  omega

end Coarse
end Plaquette
