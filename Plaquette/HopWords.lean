module

public import Plaquette.IntegerCoeff
public import Plaquette.Deformation
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! An absolutely summable word expansion in a noncommutative algebra. The time step here is a Taylor index, not a Trotter limit. -/
@[expose] public section
noncomputable section
open Finset Filter Topology
namespace Plaquette
namespace Harmonic


abbrev Words (I : Type) := Σ n : ℕ, Fin n → I

variable {I M : Type}

def contract [Monoid M] (A : I → M) : ∀ {n : ℕ}, (Fin n → I) → M
  | 0, _ => 1
  | n+1, w => A (w 0) * contract A (fun i : Fin n => w i.succ)

theorem contraction [Fintype I] [Semiring M] (A : I → M) (n : ℕ) :
    ∑ w : Fin n → I, contract A w = (∑ i, A i)^n := by
  induction n with
  | zero => simp [contract]
  | succ n ih =>
    let e := Fin.consEquiv (fun _ : Fin (n+1) => I)
    rw [← e.sum_comp,Fintype.sum_prod_type,pow_succ',← ih,Finset.sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact sum_congr rfl fun w _ => by simp [e,contract]

theorem contract_norm [NormedRing M] [NormOneClass M] (A : I → M) {n : ℕ} (w : Fin n → I) :
    ‖contract A w‖ ≤ contract (fun i => ‖A i‖) w := by
  induction n with
  | zero => simp [contract]
  | succ n ih =>
    rw [contract,contract]
    exact (norm_mul_le ..).trans (mul_le_mul_of_nonneg_left (ih _) (norm_nonneg _))

open NormedSpace

def term [NormedRing M] [NormedAlgebra ℝ M] (A : I → M) (w : Words I) :=
  (w.1.factorial : ℝ)⁻¹ • contract A w.2

variable [Fintype I] [NormedRing M] [NormOneClass M] [NormedAlgebra ℝ M] [CompleteSpace M]

theorem term_sum (A : I → M) :
    HasSum (term A) (exp (∑ i, A i)) := by
  have hx : HasSum (fun n : ℕ => (n.factorial : ℝ)⁻¹ • (∑ i, A i)^n) (exp (∑ i, A i)) := by
    simpa only [expSeries_apply_eq] using expSeries_hasSum_exp (𝕂 := ℝ) (∑ i, A i)
  refine hx.sigma_of_hasSum (fun n => ?_) ?_
  · convert hasSum_fintype (fun w : Fin n → I => term A ⟨n,w⟩) using 1
    simp only [term,← Finset.smul_sum,contraction]
  apply Summable.of_norm
  rw [summable_sigma_of_nonneg (fun _ => norm_nonneg _)]
  refine ⟨fun _ => (hasSum_fintype _).summable,?_⟩
  let B := fun i => ‖A i‖
  have hb : Summable (fun n : ℕ => (n.factorial : ℝ)⁻¹ • (∑ i, B i)^n) := by
    simpa only [expSeries_apply_eq] using (expSeries_hasSum_exp (𝕂 := ℝ) (∑ i, B i)).summable
  apply Summable.of_nonneg_of_le (fun _ => tsum_nonneg (fun _ => norm_nonneg _)) _ hb
  intro n
  rw [tsum_fintype,← contraction,Finset.smul_sum]
  refine sum_le_sum fun w _ => ?_
  simp only [term,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) n.factorial),smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (contract_norm A w) (by positivity)

end Harmonic
end Plaquette
