module

public import Plaquette.SlotSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Derive the stage and amplified majorant from the original-label budgets alone. -/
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


variable {d : Plan n} {q : Label n → ℝ} {r : ℝ} {f : Label n → Site n → ℝ}
    (g : Grant s h j k d q f)

include g

theorem Grant.stage (z : Zoom n j k b) :
    Stage s h j k (slots n j) home (place j) (basal d.source) (d.output j k)
      (basal (d.cash j)) (sumSlot j q f) :=
  ⟨z.scale_lt.le,reach_step z,place_move,place_in z.scale_lt.le,g.old,g.new,d.split j k⟩

theorem Grant.cash :
    ∀ x ∈ slots n j, ‖basal (d.cash j) x‖ ≤ sumSlot j q f x := by
  rintro ⟨X,o⟩ hx
  cases o
  · exact g.scalar _ (mem_slots.mp hx)
  simp only [basal,retain,norm_zero]
  exact (g.old _ hx).cost.nonneg

variable (z : Wide n j k b) (hr : 9 ≤ r)
    (l : LocalSum j (labels n j) id (paidRate j r id (disburse q (funded j f))) M)

include z hr l

theorem Grant.room :
    Room j k b r M (slots n j) home (sumSlot j q f) (basal (d.cash j)) := by
  have hp := fun x hx => (g.old x hx).cost.nonneg
  refine ⟨z,hr,fun _ h => mem_slots.mp h,hp,g.cash,?_,l.base,?_,?_⟩
  · rintro ⟨X,t⟩ _ ht
    cases t
    · exact ite_eq_right (show ¬ tiles j X ≤ 1 from ht)
    rfl
  · exact fun x hx => mul_nonneg (charge_pos (by linarith : 1 ≤ r) _ _).le (hp x hx)
  intro o
  rw [sumSlot,slot_sum]
  exact l.bound o

variable (he : enough b r 1 M)

include he

theorem Grant.nonzero : d.amount j k ≠ 0 := by
  rw [Plan.amount,← gas_slots]
  exact (g.room z hr l).nozero he (Subset.refl _)

def assembly (j : ℕ) (F : Batch n) := gas (band n (reach j)) F (labels n j)

theorem Grant.update : roll j k (assembly j d.source) = d.amount j k • assembly k (d.next j k) := by
  have p := g.room z hr l
  have hh := (g.stage z.toZoom).update (p.nozero he (Subset.refl _))
    (fun _ hx => p.nozero he (singleton_subset_iff.mpr hx))
  rw [gas_slots,mid,gas_slots,Plan.output,press_place] at hh
  exact hh

end Coarse
end Plaquette
