module

public import Plaquette.TiltGrant
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Regroup the paid local mass at a finer scale by the new labels, without paying twice for any slot. -/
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


variable {r : ℝ}

theorem press_cost (hr : 1 ≤ r) (hm : ∀ x ∈ D, Good s h k (Y₀ x) (p x) (m x))
    (hv : ∀ x ∈ D, Y₀ x ⊆ X₀ x) (hn : ∀ x ∈ D, Y₀ x ∈ labels n k)
    (hl : LocalSum k D X₀ (paidRate k r X₀ m) M) :
    Sized s h k r (press Y₀ p D) M := by
  have hu := fun x hx => (hm x hx).cost.nonneg
  refine ⟨_,fun X _ => press_good hm X,hl.base,
    fun X _ => mul_nonneg (charge_pos hr _ _).le (press_pos hu _ X),fun o => ?_⟩
  simp only [paidRate,id_eq]
  rw [sum_press hn]
  refine le_trans ?_ ((hl.move hv).bound o)
  refine sum_le_sum fun x hx => ?_
  have hd := (mem_around.mp hx).1
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hr (Nat.sub_le_sub_right
    (tiles_le (j:=k) le_rfl (hv _ hd)) 1)) (hu x hd)

theorem press_cost_slots (hj : j ≤ k) (hr : 1 ≤ r) {u : Batch n} {v : Offer n}
    {q : Label n → ℝ} {f : Label n → Site n → ℝ}
    (g : ∀ X ∈ labels n j, Good s h k X (u X) (q X))
    (l : ∀ X ∈ labels n j, ∀ o, valid j X o → Good s h k {o} (v X o) (f X o))
    (hl : LocalSum k (labels n j) id (paidRate k r id (disburse q (funded j f))) M) :
    Sized s h k r (restrictTo j u + singleSite (atSite j v)) M := by
  rw [← press_place]
  have hm : ∀ x ∈ slots n j,
      Good s h k (place j x) (retain u (funded j v) x) (sumSlot j q f x) := by
    rintro ⟨X,_|o⟩ hx
    · exact g X (mem_slots.mp hx)
    simp only [sumSlot,place,retain,funded]; split
    · exact l _ (mem_slots.mp hx) _ (by assumption)
    exact Good.zero ..
  refine press_cost hr hm (fun x hx => (place_move x hx).sub) (place_in hj)
    ⟨hl.base,fun _ hx => mul_nonneg (charge_pos hr _ _).le (hm _ hx).cost.nonneg,fun o => ?_⟩
  refine le_trans ?_ (hl.bound o)
  simp only [around,sum_filter,slots_sum]
  refine sum_le_sum fun X _ => ?_
  simp only [paidRate,sumSlot,home,retain,disburse,id_eq]
  by_cases he : Near X (spanR k) o <;> simp [he,mul_add,mul_sum]

end Coarse
end Plaquette
