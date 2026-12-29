module

public import Plaquette.ExactLim
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The discrete Gaussian in pair units. Its exact variance is strictly positive for each positive finite K. -/
@[expose] public section
noncomputable section
open Finset Filter Topology
namespace Plaquette
namespace PairLimit
open Harmonic



def single (K : ℝ) (j : ℤ) := Real.exp (-((j:ℝ)^2)/(2*K))
def weighted (K : ℝ) (j : ℤ) := (j:ℝ)^2 * single K j
def shape (K : ℝ) (m : Winding) := single K (m false) * single K (m true)
def theta (K : ℝ) := ∑' j, single K j
def variance (K : ℝ) := (∑' j, weighted K j) / theta K

variable {K : ℝ}
theorem single_pos (K : ℝ) (m : ℤ) : 0 < single K m := Real.exp_pos _

theorem single_bound (h : 0 < K) (j : ℤ) :
    single K j ≤ Real.exp (1/(2*K)) * Real.exp (|(j:ℝ)| * -(1/(2*K))) := by
  rw [single,← Real.exp_add,Real.exp_le_exp]
  field_simp
  nlinarith [sq_abs (j:ℝ),sq_nonneg (|(j:ℝ)|-1)]

theorem single_sum (h : 0 < K) : Summable (single K) :=
  Summable.of_nonneg_of_le (fun j => (single_pos K j).le) (single_bound h)
    ((sum_shell (s:=1/(2*K)) (by positivity)).mul_left _).summable

theorem weighted_bound (h : 0 < K) (j : ℤ) : weighted K j ≤ 4*K * single (2*K) j := by
  have hh : 0 < 4*K := by positivity
  have hb := Real.add_one_le_exp ((j:ℝ)^2 / (4*K))
  have hd : (j:ℝ)^2 ≤ Real.exp ((j:ℝ)^2 / (4*K)) * (4*K) := (div_le_iff₀ hh).mp (by linarith)
  refine (mul_le_mul_of_nonneg_right hd (single_pos K j).le).trans_eq ?_
  rw [single,single,mul_comm (Real.exp _),mul_assoc,← Real.exp_add]
  congr 2
  ring

theorem weighted_sum (h : 0 < K) : Summable (weighted K) :=
  Summable.of_nonneg_of_le (fun j => mul_nonneg (sq_nonneg _) (single_pos _ _).le)
    (weighted_bound h) ((single_sum (K:=2*K) (by positivity)).mul_left _)

theorem theta_least (h : 0 < K) : 1 ≤ theta K := by
  refine le_trans (b:=single K 0) (by simp [single])
    ((single_sum h).le_tsum 0 (fun j _ => (single_pos _ _).le))

theorem theta_pos (h : 0 < K) : 0 < theta K := lt_of_lt_of_le zero_lt_one (theta_least h)

theorem variance_pos (h : 0 < K) : 0 < variance K := by
  apply div_pos _ (theta_pos h)
  have hh : 0 < weighted K 1 := by unfold weighted single; positivity
  exact hh.trans_le ((weighted_sum h).le_tsum 1 fun j _ =>
    mul_nonneg (sq_nonneg _) (single_pos _ _).le)

theorem factor_shape (a : Bool) (m : Winding) :
    shape K m = single K (m a) * single K (m (!a)) := by
  cases a
  · rfl
  exact mul_comm _ _

theorem shape_sum (h : 0 < K) : HasSum (shape K) (theta K ^ 2) := by
  have hh := single_sum h
  rw [sq]
  exact (view false).hasSum_iff.mpr
    (hh.hasSum.mul hh.hasSum (summable_mul_of_summable_norm hh.norm hh.norm))

theorem square_sum (h : 0 < K) (a : Bool) :
    HasSum (fun j : Winding => (j a:ℝ)^2 * shape K j)
      ((∑' j, weighted K j)*theta K) := by
  have hh := weighted_sum h
  have ht := single_sum h
  have hu := hh.hasSum.mul ht.hasSum (summable_mul_of_summable_norm hh.norm ht.norm)
  refine ((view a).hasSum_iff.mpr hu).congr_fun fun m => ?_
  rw [factor_shape a]
  exact (mul_assoc _ _ _).symm

end PairLimit
end Plaquette
