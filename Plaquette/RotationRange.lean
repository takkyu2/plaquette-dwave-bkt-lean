module

public import Plaquette.Drive
public import Plaquette.Brackets
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel

/-! A volume-independent local bound for non-unitary imaginary-time evolution. Iterating a halving of the comparison constant avoids a series of nested commutators. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
open scoped Matrix.Norms.L2Operator
namespace Beads
open Tensor Plaquette.Lattice NormedSpace

variable {κ : Type} [Fintype κ] [DecidableEq κ]

variable {E : Type} [Fintype E] [DecidableEq E]
  {Z : E → Sq κ} {U : Finset E} {A : Sq κ} {g J M : ℝ} {d : ℕ}

def Enabled (Z : E → Sq κ) (U : Finset E) (A : Sq κ) : Prop :=
  ∀ i ∉ U, Commute (Z i) A

def Radius (Z : E → Sq κ) (d : ℕ) (J : ℝ) : Prop :=
  0 ≤ J ∧ (∀ i, ‖Z i‖ ≤ J) ∧ ∀ i, ∃ U : Finset E, U.card ≤ d ∧ Enabled Z U (Z i)

def Allow (Z : E → Sq κ) (J g M : ℝ) : Prop :=
  ∀ U A, Enabled Z U A → ∀ t ∈ Set.Icc 0 g,
    ‖rot (∑ i, Z i) t A‖ ≤ M * Real.exp (12 * J * (U.card:ℝ) * t) * ‖A‖

omit [Fintype E] [DecidableEq κ] in
theorem Enabled.ad {V : Finset E} {B : Sq κ} (ha : Enabled Z U A)
    (hb : Enabled Z V B) : Enabled Z (U ∪ V) (lie B A) := by
  intro i hi
  rw [mem_union,not_or] at hi
  have hf := ha _ hi.1
  have hg := hb _ hi.2
  exact (hg.mul_right hf).sub_right (hf.mul_right hg)

omit [DecidableEq κ] [DecidableEq E] in
theorem Enabled.sum (ha : Enabled Z U A) :
    lie (∑ i, Z i) A = ∑ i ∈ U, lie (Z i) A := by
  rw [lie_first]
  exact (sum_subset (subset_univ _) fun i _ hi => lie_eq_zero (ha _ hi)).symm

omit [Fintype E] in
theorem enlarged (h : Radius Z d J) {t : ℝ} (ht : 0 ≤ t)
    (hb : 12 * J * (d:ℝ) * t ≤ 1) (V : Finset E) (hv : V.card ≤ d) (U : Finset E) :
    Real.exp (12 * J * ((U ∪ V).card:ℝ) * t) ≤
      3 * Real.exp (12 * J * (U.card:ℝ) * t) := by
  have h₁ : ((U ∪ V).card:ℝ) ≤ U.card + (d:ℝ) := by
    exact_mod_cast (card_union_le U V).trans (Nat.add_le_add_left hv _)
  have hj := h.1
  have he := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁
    (by positivity : 0 ≤ 12*J)) ht
  refine le_trans (Real.exp_le_exp.mpr (show 12*J*((U ∪ V).card:ℝ)*t ≤
    1+12*J*(U.card:ℝ)*t by linarith)) ?_
  rw [Real.exp_add]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.exp_one_lt_d9]) (Real.exp_pos _).le

theorem halve (h : Radius Z d J) (hg : 12*J*(d:ℝ)*g ≤ 1)
    (hm : 1 ≤ M) (hl : Allow Z J g (2*M)) : Allow Z J g M := by
  intro U A ha
  have hj := h.1
  apply fence hm
  intro t ht
  have ht₁ : 12*J*(d:ℝ)*t ≤ 1 := (mul_le_mul_of_nonneg_left ht.2 (by positivity)).trans hg
  rw [ha.sum,rot_sum]
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ _ ∈ U, (2*M) * (3*Real.exp (12*J*(U.card:ℝ)*t)) * (2*J*‖A‖) := by
      refine sum_le_sum fun i _ => ?_
      obtain ⟨V,hv,hi⟩ := h.2.2 i
      have hb := enlarged h ht.1 ht₁ V hv U
      have hx : ‖lie (Z i) A‖ ≤ 2*J*‖A‖ :=
        (lie_norm _ _).trans (by gcongr; exact h.2.1 i)
      refine (hl _ _ (ha.ad hi) t ht).trans ?_
      exact mul_le_mul (mul_le_mul_of_nonneg_left hb (by positivity)) hx
        (norm_nonneg _) (by positivity)
    _ = _ := by rw [sum_const,nsmul_eq_mul]; ring

theorem short_range (h : Radius Z d J) (hg : 12*J*(d:ℝ)*g ≤ 1) (hp : 0 ≤ g)
    (ha : Enabled Z U A) :
    ‖rot (∑ i, Z i) g A‖ ≤ Real.exp (12 * J * (U.card:ℝ) * g) * ‖A‖ := by
  have hj := h.1
  obtain ⟨n,hn⟩ := global_cost (∑ i, Z i) hp
  have h₀ : Allow Z J g (2^n) := by
    intro V B _ t ht
    have ht₀ := ht.1
    exact (hn B t ht).trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity))) (norm_nonneg B))
  have hx : ∀ k : ℕ, Allow Z J g (2^k) → Allow Z J g 1 := by
    intro k hk
    induction k with
    | zero => simpa using hk
    | succ k ih =>
      rw [pow_succ'] at hk
      exact ih (halve h hg (one_le_pow₀ (by norm_num)) hk)
  simpa only [one_mul] using hx n h₀ U A ha g ⟨hp,le_rfl⟩

end Beads
end Plaquette
