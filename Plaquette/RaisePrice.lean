module

public import Plaquette.BlockPrice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Inflate singleton prices before summation. One common power of the spatial weight comes back from each component. -/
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

variable {α : Type} {A B E : Finset α} {H : Contact α}
    {L : α → Label n} {W : α → Word n} {c u : α → ℂ} {D : Coarse.Background n}
    {d : α → ℝ}
variable {z : ℝ} {e : α → ℕ} {C : Finset (Finset α)} {f : α → ℝ} {t : ℕ}


def raisePrice (L : α → Label n) (r z : ℝ) (e : α → ℕ) (f : α → ℝ) (i : α) :=
  z^e i * (full 0 r (L i) * Real.exp (tiles 0 (L i))) * f i

theorem full_exp (hr : 1 ≤ r) (X : Label n) :
    full 0 r X * Real.exp (tiles 0 X) ≤ full 0 (3*r) X := by
  rw [full,full,mul_pow,mul_comm ((3:ℝ)^_),← mul_one (tiles 0 X:ℝ),Real.exp_nat_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le
    (by linarith [Real.exp_one_lt_d9]) _) (pow_nonneg (by linarith) _)

theorem boosted (hr : 1 ≤ r) (hz : 1 ≤ z) (hf : ∀ i ∈ A, 0 ≤ f i)
    (ht : t ≤ ∑ i ∈ A, e i) (ha : (region L A).Nonempty) :
    r * z^t * paidRate 0 r (region L) (flat f) A *
      (∏ i ∈ A, Real.exp (tiles 0 (L i))) ≤ flat (raisePrice L r z e f) A := by
  have hr' : 0 ≤ r := by linarith
  have hz' : 0 ≤ z := by linarith
  rw [paidRate,show r * z^t * (Coarse.charge 0 r (region L A) * flat f A) * (∏ i ∈ A, Real.exp (tiles 0 (L i))) =
      z^t * (full 0 r (region L A) * (∏ i ∈ A, Real.exp (tiles 0 (L i)))) * flat f A by
        rw [full_eq _ _ ha]; ring]
  simp only [flat,raisePrice,prod_mul_distrib]
  rw [Finset.prod_pow_eq_pow_sum]
  apply mul_le_mul_of_nonneg_right _ (prod_nonneg hf)
  refine mul_le_mul (pow_le_pow_right₀ hz ht) ?_ (mul_nonneg (pow_nonneg hr' _)
    (prod_nonneg fun _ _ => (Real.exp_pos _).le)) (by positivity)
  refine (mul_le_mul_of_nonneg_right (show full 0 r (region L A) ≤ ∏ i ∈ A, full 0 r (L i) by
    unfold full; rw [Finset.prod_pow_eq_pow_sum]; exact pow_le_pow_right₀ hr (tiles_region ..))
    (prod_nonneg fun i (_ : i ∈ A) => (Real.exp_pos (tiles 0 (L i))).le)).trans ?_
  exact le_rfl

end Seed
end Plaquette
