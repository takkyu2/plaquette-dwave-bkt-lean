module

public import Plaquette.Sized
public import Plaquette.MoveMode
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Paid mass of a spatially constant activity on the point labels. -/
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

variable {F K L : Batch n} {q w₀ : Label n → ℝ} {r t₀ p₀ : ℝ} {t : ℂ}


@[simp] theorem single_value {R : Type} [AddCommMonoid R] (u : Site n → R) (o : Site n) :
    singleSite u {o} = u o := by
  simp [singleSite]

theorem single_nil {R : Type} [AddCommMonoid R] (u : Site n → R) (he : ¬ ∃ o, X = {o}) :
    singleSite u X = 0 :=
  sum_eq_zero fun o _ => ite_eq_right (fun h => he ⟨o,h.symm⟩)

theorem valid_self (j : ℕ) (o : Site n) : valid j {o} o :=
  ⟨(tiles_card j _).trans (card_singleton _).le,mem_singleton_self _⟩


def pointRate (n : ℕ) (M : ℝ) := singleSite (fun _ : Site n => M)

theorem point_sum (j : ℕ) (r M : ℝ) (o : Site n) :
    ∑ X ∈ around (labels n j) id (spanR j) o, paidRate j r id (pointRate n M) X =
    ((square o (spanR j)).card:ℝ)*M := by
  simp only [pointRate,paidRate,id_eq,singleSite,mul_sum]
  rw [sum_comm]
  conv_rhs => rw [← nsmul_eq_mul,← sum_const, square, sum_filter]
  refine sum_congr rfl fun x _ => ?_
  have hu : ({x}:Label n) ∈ around (labels n j) id (spanR j) o ↔ R (x-o) ≤ spanR j := by
    rw [mem_around,and_iff_right (one_label _ _)]
    simp [Near,reverse_dist o x]
  by_cases hx : R (x-o) ≤ spanR j
  · rw [ite_eq_left hx,sum_eq_single_of_mem _ (hu.mpr hx)]
    · simp [single_charge]
    exact fun X _ h => by simp [Ne.symm h]
  rw [ite_eq_right hx]
  exact sum_eq_zero fun X h => by
    have ht : ({x}:Label n) ≠ X := by rintro rfl; exact hx (hu.mp h)
    simp [ht]

theorem point_local (n j : ℕ) (r : ℝ) (hm : 0 ≤ M) :
    LocalSum j (labels n j) id (paidRate j r id (pointRate n M)) (9*lengthR j^2*M) := by
  refine ⟨by positivity,?_,fun o => ?_⟩
  · intro X _
    by_cases hx : ∃ o, X = {o}
    · obtain ⟨o,rfl⟩ := hx; simpa [paidRate,single_charge,pointRate]
    simp [paidRate,pointRate,single_nil _ hx]
  rw [point_sum]
  apply mul_le_mul_of_nonneg_right _ hm
  refine (square_upper ..).trans ?_
  change (2*lengthR j+1)^2 ≤ _
  nlinarith [one_length j]

end Coarse
end Plaquette
