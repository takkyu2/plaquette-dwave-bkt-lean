module

public import Plaquette.ColorHeat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A diagonal bound for matrix entries that can change in the interpolation. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Odd
open scoped symmDiff

open Tensor NormedSpace Net
open scoped Matrix.Norms.Operator
variable {κ : Type} {n : ℕ}

def test (b : Bool) : ℝ := if b then 1 else 0

theorem test_nn (b : Bool) : 0 ≤ test b := by unfold test; split <;> norm_num

def event [DecidableEq κ] (b : κ → Bool) : Sq κ := diagonal fun i => test (b i)

variable [Fintype κ] [DecidableEq κ]
theorem event_proj (b : κ → Bool) : Projection (event b) where
  symm := diagonal_transpose _
  idem := by
    rw [event,diagonal_mul_diagonal]
    exact congrArg _ (funext fun i => by cases h : b i <;> simp [test])

theorem event_sum (b : κ → Bool) (x : κ → ℝ) :
    x ⬝ᵥ (event b *ᵥ x) = ∑ i, test (b i) * (x i)^2 := by
  rw [event,dotProduct]
  exact sum_congr rfl fun _ _ => by rw [mulVec_diagonal]; ring

def oddAt (p : κ → Site n → Bool) (v : Site n) : Sq κ :=
  event fun i => p i v

def pairCost (p : κ → Site n → Bool) (x : κ → ℝ) (e : Bond n) :=
  x ⬝ᵥ (oddAt p e.1 *ᵥ x) + x ⬝ᵥ (oddAt p (tip e) *ᵥ x)

def lit (p : κ → Site n → Bool) (U : Finset (Bond n)) (i : κ) :=
  decide (∃ e ∈ U, hit p e i = true)

variable (p : κ → Site n → Bool) (x : κ → ℝ)

theorem pair_nn (e : Bond n) : 0 ≤ pairCost p x e :=
  add_nonneg ((event_proj _).nonneg _) ((event_proj _).nonneg _)

omit [Fintype κ] [DecidableEq κ] in
theorem lit_bound (U : Finset (Bond n)) (i : κ) :
    test (lit p U i) ≤ ∑ e ∈ U, (test (p i e.1) + test (p i (tip e))) := by
  have h (e : Bond n) (_ : e ∈ U) : 0 ≤ test (p i e.1) + test (p i (tip e)) :=
    add_nonneg (test_nn _) (test_nn _)
  cases hh : lit p U i with
  | false => exact sum_nonneg h
  | true =>
    obtain ⟨e,he,hc⟩ := of_decide_eq_true hh
    apply le_trans _ (single_le_sum h he)
    unfold hit at hc
    cases ha : p i e.1 <;> cases hb : p i (tip e) <;>
      simp [ha,hb] at hc <;> norm_num [test]

theorem lit_le (U : Finset (Bond n)) :
    x ⬝ᵥ (event (lit p U) *ᵥ x) ≤ ∑ e ∈ U, pairCost p x e := by
  simp only [pairCost,oddAt,event_sum,← sum_add_distrib]
  rw [sum_comm (s:=U)]
  refine sum_le_sum fun i _ => ?_
  simp only [← add_mul,← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (lit_bound p U i) (sq_nonneg _)

theorem pair_total (A : Finset (Bond n)) :
    ∑ f : Bond n, ∑ e ∈ A ∩ near f, pairCost p x e ≤ 8 * ∑ e ∈ A, pairCost p x e := by
  have he (f : Bond n) : A ∩ near f = A.filter (fun e => f ∈ near e) := by
    ext e
    simp only [mem_inter,mem_filter]
    exact and_congr_right fun _ => shared.trans mem_union.symm
  simp only [he,sum_filter]
  rw [sum_comm,Finset.mul_sum]
  refine sum_le_sum fun e _ => ?_
  rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast near_card e) (pair_nn p x e)

end Odd
end Plaquette
