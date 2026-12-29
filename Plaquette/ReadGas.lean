module

public import Plaquette.FlowChoose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Exact evaluation at the terminal covariance and the contribution of the empty configuration. -/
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


def read (j : ℕ) (F : Batch n) := act (assembly j F) (finish j)

theorem read_step {c : ℂ} (he : roll j k (assembly j F) = c • assembly k L) :
    read j F = c * read k L := by
  rw [read,read,← act_smul,← he,roll,exact_evolve]

theorem read_error (j : ℕ) (F : Batch n) :
    read j F - 1 = ∑ A ∈ (labels n j).powerset.erase ∅,
      act (term (band n (reach j)) F A) (finish j) := by
  have he : act (term (band n (reach j)) F ∅) (finish j) = 1 := by
    rw [term_empty,act_unit]
    simp [finish,cook_origin]
  rw [sum_erase_eq_sub (show ∅ ∈ (labels n j).powerset by simp),he]
  unfold read assembly gas
  change collect (finish j) _ - 1 = _
  rw [map_sum]; rfl

theorem Rates.finish_total (a : Rates s h j r F q M) (hh : 0 ≤ h) {A : Finset (Label n)} (ha : A ⊆ labels n j) :
    ‖act (term (band n (reach j)) F A) (finish j)‖ ≤ flat q A := by
  apply Test.Bound.close (X:=region id A) (s:=s) _ hh
  refine (select_good (X₀:=id) ?_ (fun X hx => a.good X (ha hx))).cost
  intro X _ Y _ h₀ x hx y hy
  have hf : Far (reach j) X Y := by
    by_contra hv; exact h₀ (Or.inr hv)
  have := hf x hx y hy
  unfold apart reach at *
  omega

theorem prod_scalar_exp (hp : ∀ x ∈ A, 0 ≤ m x) :
    ∏ x ∈ A, (m x + 1) ≤ ∏ x ∈ A, Real.exp (m x) := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert x A hx ih =>
    rw [prod_insert hx,prod_insert hx]
    have hv := fun y hy => hp y (mem_insert_of_mem hy)
    exact mul_le_mul (Real.add_one_le_exp _) (ih hv)
      (prod_nonneg fun y hy => add_nonneg (hv y hy) zero_le_one) (Real.exp_pos _).le

theorem Rates.error_le (g : Rates s h j r F q M) (hh : 0 ≤ h) :
    ‖read j F-1‖ ≤ Real.exp (∑ X ∈ labels n j, q X) - 1 := by
  rw [read_error]
  refine (norm_sum_le ..).trans ((sum_le_sum (fun A ha =>
    g.finish_total hh (mem_powerset.mp (mem_of_mem_erase ha)))).trans ?_)
  rw [sum_erase_eq_sub (show ∅ ∈ (labels n j).powerset by simp)]
  simp only [flat,prod_empty,← prod_add_one,Real.exp_sum]
  exact sub_le_sub (prod_scalar_exp (m:=q) (fun X hx => (g.good X hx).cost.nonneg)) le_rfl

end Coarse
end Plaquette
