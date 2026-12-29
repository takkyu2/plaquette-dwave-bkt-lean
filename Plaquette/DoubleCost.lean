module

public import Plaquette.CapSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Amplification charges the common support once and the counting parameter once per occurrence, including overlaps. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Polymer
open scoped Classical

variable {α : Type} {G : Contact α} {A B D E U V : Finset α} {x y : α}

variable [DecidableEq α] {L N d r : α → ℝ} {w : α → ℂ} {t : ℝ}

def price (t : ℝ) (r L : α → ℝ) (x : α) := t * (Real.exp (r x) * L x)

omit [DecidableEq α] in
theorem flat_mul (f g : α → ℝ) (A : Finset α) :
    flat (fun x => f x * g x) A = flat f A * flat g A := prod_mul_distrib

omit [DecidableEq α] in
theorem flat_price (A : Finset α) (t : ℝ) (r L : α → ℝ) :
    flat (price t r L) A = t^A.card * flat (fun x => Real.exp (r x) * L x) A := by
  unfold price
  rw [flat_mul]
  simp only [flat,prod_const]

omit [DecidableEq α] in
theorem one_flat (h : ∀ x ∈ A, 1 ≤ L x) : 1 ≤ flat L A := by
  classical
  simpa only [prod_const_one,flat] using prod_cost (A:=A) (f:=fun _ => 1) (fun _ _ => zero_le_one) h

theorem flat_union (h : ∀ x ∈ D, 1 ≤ L x) (ha : A ⊆ D) (hb : B ⊆ D) :
    flat L (A∪B) ≤ flat L A * flat L B := by
  have he : flat L (A∪B) * flat L (A∩B) = flat L A * flat L B := prod_union_inter
  rw [← he]
  exact le_mul_of_one_le_right (zero_le_one.trans (one_flat fun _ hx => h _ (union_subset ha hb hx)))
    (one_flat fun _ hx => h _ (ha (mem_inter.mp hx).1))

theorem price_pair (ht : 1 ≤ t) (hr : ∀ x ∈ D, 0 ≤ r x) (hl : ∀ x ∈ D, 1 ≤ L x)
    (ha : A ⊆ D) (hb : B ⊆ D) (he : 2 ≤ A.card + B.card) :
    t^2 * flat (fun x => Real.exp (r x)) (A∪B) * flat L (A∪B) ≤
      flat (price t r L) A * flat (price t r L) B := by
  have hp : ∀ x ∈ D, 1 ≤ Real.exp (r x) * L x :=
    fun _ hx => one_le_mul_of_one_le_of_one_le (Real.one_le_exp_iff.mpr (hr _ hx)) (hl _ hx)
  rw [mul_assoc,← flat_mul,flat_price,flat_price B,mul_mul_mul_comm,← pow_add]
  exact mul_le_mul (pow_le_pow_right₀ ht he) (flat_union hp ha hb)
    (zero_le_one.trans (one_flat fun _ hx => hp _ (union_subset ha hb hx))) (by
      have := zero_le_one.trans ht; positivity)

end Polymer
end Plaquette
