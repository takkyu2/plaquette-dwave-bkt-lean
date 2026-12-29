module

public import Plaquette.DoubleCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A quadratic estimate for the entire nonlinear part of the normalized finite sum. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Polymer
open scoped Classical

variable {α : Type} {G : Contact α} {A B D E U V : Finset α} {x y : α}

variable [DecidableEq α] {L N d r : α → ℝ} {w : α → ℂ} {t : ℝ}
    {F : Finset α → Finset α → ℝ}

structure Boost (G : Contact α) (D : Finset α) (t : ℝ) (L N r d : α → ℝ)
    (w : α → ℂ) : Prop where
  large : 1 ≤ t
  growth : ∀ x ∈ D, 1 ≤ L x
  extra : ∀ x ∈ D, 0 ≤ r x
  nonneg : ∀ x ∈ D, 0 ≤ N x
  up : ∀ x ∈ D, price t r L x * N x ≤ d x
  const : ∀ x ∈ D, price t r L x * ‖w x‖ ≤ d x
  sparse : Sparse G d D

variable (c : Boost G D t L N r d w)

include c in
omit [DecidableEq α] in
theorem Boost.one (x : α) (hx : x ∈ D) : 1 ≤ price t r L x :=
  one_le_mul_of_one_le_of_one_le c.large
    (one_le_mul_of_one_le_of_one_le (Real.one_le_exp_iff.mpr (c.extra x hx)) (c.growth x hx))

include c in
theorem Boost.single (ha : A ⊆ D) (hb : B ⊆ D) (he : 2 ≤ A.card+B.card) (U : Finset α) :
    t^2 * flat (fun x => Real.exp (r x)) (A∪B) * flat L (A∪B) *
      (flat N A * ‖piece G w U B‖) ≤ flat d A * heap G d B := by
  have hp : 0 ≤ flat N A := prod_nonneg fun _ hx => c.nonneg _ (ha hx)

  refine (mul_le_mul_of_nonneg_right (price_pair c.large c.extra c.growth ha hb he)
    (mul_nonneg hp (norm_nonneg _))).trans ?_
  rw [mul_mul_mul_comm]
  refine mul_le_mul ?_ (c.sparse.uniform c.one c.const hb U)
    (mul_nonneg (zero_le_one.trans (one_flat fun _ hx => c.one _ (hb hx))) (norm_nonneg _))
    (prod_nonneg fun _ hx => c.sparse.nonneg _ (ha hx))
  rw [← flat_mul]
  exact prod_cost (fun _ hx => mul_nonneg (zero_le_one.trans (c.one _ (ha hx)))
    (c.nonneg _ (ha hx))) fun _ hx => c.up _ (ha hx)

def many (G : Contact α) (N : α → ℝ) (w : α → ℂ)
    (block : Finset α → Finset α) (A B : Finset α) :=
  if 2 ≤ A.card + B.card then flat N A * ‖piece G w (block A) B‖ else 0

include c in
theorem Boost.two (ha : A ⊆ D) (block : Finset α → Finset α) :
    t^2 * (flat L A * fuse (many G N w block) A) *
      (∏ y ∈ A, Real.exp (r y)) ≤ both (flat d) (heap G d) A := by
  rw [mul_right_comm,← mul_assoc]
  unfold both fuse
  simp only [mul_sum]
  refine sum_le_sum fun U hu => sum_le_sum fun V hv => ?_
  have hs := (mem_powerset.mp hu).trans ha
  have ht := (mem_powerset.mp hv).trans ha
  by_cases he : U∪V=A
  · rw [ite_eq_left he,ite_eq_left he,many]
    split
    · rename_i h
      rw [← he]
      exact c.single hs ht h _
    rw [mul_zero]
    exact mul_nonneg (prod_nonneg fun _ hx => c.sparse.nonneg _ (hs hx)) (norm_nonneg _)
  rw [ite_eq_right he,ite_eq_right he,mul_zero]

include c in
theorem Boost.high {H : Contact α} {W : Finset α} {S : Finset (Finset α)}
    (hr : ∀ x ∈ D, 8*∑ y ∈ hood H D x, d y ≤ r x)
    (he : ∀ x ∈ D, ∀ y ∈ D, G.hit x y → H.hit x y)
    (hw : W ⊆ D) (hs : ∀ A ∈ S, A ⊆ D ∧ Linked H A ∧ ∃ x ∈ W, x ∈ A)
    (block : Finset α → Finset α) :
    t^2 * ∑ A ∈ S, flat L A * fuse (many G N w block) A ≤ 4*∑ x ∈ W, d x :=
  (flat_law H c.sparse.nonneg).pair_region c.sparse.nonneg hr c.sparse he hw hs
    (fun _ h => c.two (hs _ h).1 block)

end Polymer
end Plaquette
