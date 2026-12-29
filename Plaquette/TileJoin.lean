module

public import Plaquette.TileCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Subadditivity under unions and monotonicity under relocation, with no dependence on the number of sites per label. -/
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


theorem tiles_add (j : ℕ) (X Y : Label n) :
    tiles j (X∪Y) ≤ tiles j X + tiles j Y := by
  let U := centers j (X∪Y)
  have hf : Fits (pixel n (spanR j)) U := spaced j _
  have hu : U \ X ⊆ Y := by
    intro y hy
    obtain ⟨hy,hx⟩ := mem_sdiff.mp hy
    exact (mem_union.mp (centers_in _ _ hy)).resolve_left hx
  have ht := add_le_add (tiles_lower hu (hf.sub sdiff_subset))
    (tiles_lower (show U∩X ⊆ X from inter_subset_right) (hf.sub inter_subset_left))
  rw [card_sdiff_add_card_inter,add_comm (tiles j Y)] at ht
  exact ht

theorem tiles_region (j : ℕ) (L : α → Label n) (A : Finset α) :
    tiles j (region L A) ≤ ∑ x ∈ A, tiles j (L x) := by
  induction A using Finset.induction_on with
  | empty =>
    rw [sum_empty,region_empty]
    exact tiles_card j _
  | @insert x A hx ih =>
    rw [show region L (insert x A) = L x ∪ region L A by simp [region],sum_insert hx]
    exact (tiles_add ..).trans (Nat.add_le_add_left ih _)

theorem charge_region {a₀ : ℝ} (ha : 1 ≤ a₀) (j : ℕ) (L : α → Label n)
    (A : Finset α) :
    charge j a₀ (region L A) ≤ flat (fun x => full j a₀ (L x)) A := by
  unfold flat full charge
  rw [Finset.prod_pow_eq_pow_sum]
  exact pow_le_pow_right₀ ha (le_trans (Nat.sub_le _ _) (tiles_region ..))

theorem charge_moved {a₀ : ℝ} (ha : 1 ≤ a₀) (j : ℕ) (hm : ∀ x ∈ A, Y₀ x ⊆ X₀ x) :
    charge j a₀ (region Y₀ A) ≤ flat (fun x => full j a₀ (X₀ x)) A :=
  le_trans (pow_le_pow_right₀ ha (Nat.sub_le_sub_right
    (tiles_le (j:=j) le_rfl (region_sub hm)) 1)) (charge_region ha j X₀ A)

end Coarse
end Plaquette
