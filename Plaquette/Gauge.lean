module

public import Plaquette.Shift
public import Plaquette.Pressure
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Real exponential charge twist on signed matrices.
Only the even part enters the pressure comparison. -/

@[expose] public section
noncomputable section

open Matrix Finset NormedSpace
open scoped Matrix.Norms.Operator

namespace Plaquette

variable {I : Type} {A B : Matrix I I ℝ} {v : I → ℝ} {p : ℝ}

def tilt (v : I → ℝ) (A : Matrix I I ℝ) : Matrix I I ℝ :=
  Matrix.of fun i j => Real.exp (v i - v j) * A i j

def cost (v : I → ℝ) (A : Matrix I I ℝ) : Matrix I I ℝ :=
  Matrix.of fun i j => (Real.cosh (v i - v j) - 1) * A i j

theorem Shift.tilt_eq (h : Shift v A p) : tilt v A = Real.exp p • A := by
  ext i j
  by_cases e : A i j = 0
  · simp [tilt, e]
  · simp [tilt, h i j e]

theorem Shift.cost_eq (h : Shift v A p) : cost v A = (Real.cosh p - 1) • A := by
  ext i j
  by_cases e : A i j = 0
  · simp [cost, e]
  · simp [cost, h i j e]

theorem Shift.cost_zero (h : Shift v A 0) : cost v A = 0 := by simp [h.cost_eq]

theorem cost_add (v : I → ℝ) (A B : Matrix I I ℝ) :
    cost v (A+B) = cost v A + cost v B := by ext; simp [cost, mul_add]

theorem cost_smul (v : I → ℝ) (c : ℝ) (A : Matrix I I ℝ) :
    cost v (c • A) = c • cost v A := by ext; simp [cost, mul_left_comm]

theorem cost_sum {α : Type} (v : I → ℝ) (s : Finset α) (f : α → Matrix I I ℝ) :
    cost v (∑ a ∈ s, f a) = ∑ a ∈ s, cost v (f a) := by
  ext
  simp only [cost, of_apply, Matrix.sum_apply, Finset.mul_sum]

theorem cost_transpose (v : I → ℝ) (A : Matrix I I ℝ) : cost v Aᵀ = (cost v A)ᵀ := by
  ext i j
  simp only [cost, of_apply, transpose_apply, ← neg_sub (v i) (v j), Real.cosh_neg]

theorem cost_symm (hA : A.IsSymm) (v : I → ℝ) : (cost v A).IsSymm := by
  rw [IsSymm, ← cost_transpose, hA.eq]

theorem symm_tilt (hA : A.IsSymm) (v : I → ℝ) : symmPart (tilt v A) = A + cost v A := by
  ext i j
  have e : A j i = A i j := congrFun (congrFun hA.eq i) j
  simp only [symmPart, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, tilt, cost,
    transpose_apply, of_apply, Real.cosh_eq, neg_sub, e]
  ring

-- Same scalar estimate as in QXY/Gauge.
theorem cosh_loss {x : ℝ} (h : |x| ≤ 1) : Real.cosh x - 1 ≤ x ^ 2 := by
  have h₁ : |x ^ 2 / 2| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]
    nlinarith [sq_abs x, pow_le_pow_left₀ (abs_nonneg x) h 2]
  refine (sub_le_sub_right (Real.cosh_le_exp_half_sq x) 1).trans ?_
  have e := (le_abs_self _).trans (Real.abs_exp_sub_one_le h₁)
  rw [abs_of_nonneg (by positivity : 0 ≤ x ^ 2 / 2)] at e
  linarith

variable [Fintype I]

theorem Shift.cost_bound {r : ℝ} (h : Shift v A p) (hA : Bound A r)
    (hr : 0 ≤ r) (hp : |p| ≤ 1) : Bound (cost v A) (p^2 * r) := by
  rw [h.cost_eq]
  apply (hA.smul _).mono
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.one_le_cosh p))]
  exact mul_le_mul_of_nonneg_right (cosh_loss hp) hr

theorem tilt_mul (v : I → ℝ) (A B : Matrix I I ℝ) :
    tilt v (A*B) = tilt v A * tilt v B := by
  ext i j
  simp only [tilt, of_apply, Matrix.mul_apply, Finset.mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [← sub_add_sub_cancel (v i) (v k) (v j), Real.exp_add]
  ring

theorem tilt_trace (v : I → ℝ) (A : Matrix I I ℝ) : (tilt v A).trace = A.trace := by
  simp [trace, tilt]

variable [DecidableEq I]

theorem tilt_pow (v : I → ℝ) (A : Matrix I I ℝ) (k : ℕ) :
    tilt v (A^k) = (tilt v A)^k := by
  induction k with
  | zero =>
    ext i j
    by_cases e : i = j <;> simp [e, tilt, Matrix.one_apply]
  | succ k ih => rw [pow_succ, tilt_mul, ih, pow_succ]

theorem tilt_exp (v : I → ℝ) (A : Matrix I I ℝ) :
    tilt v (exp A) = exp (tilt v A) := by
  have ent (B : Matrix I I ℝ) (i j : I) :
      HasSum (fun k : ℕ => (k.factorial : ℝ)⁻¹ * (B ^ k) i j) (exp B i j) :=
    (exp_series_hasSum_exp' (𝕂 := ℝ) B).map (entryLinearMap ℝ ℝ i j)
      (continuous_id.matrix_elem i j)
  ext i j
  refine HasSum.unique ?_ (ent (tilt v A) i j)
  refine ((ent A i j).mul_left (Real.exp (v i - v j))).congr_fun fun k => ?_
  rw [← tilt_pow, tilt, of_apply]
  ring

theorem Shift.tilt_trace_insert (h : Shift v B p) (A : Matrix I I ℝ) :
    (exp (tilt v A) * B).trace = Real.exp (-p) * (exp A * B).trace := by
  rw [← tilt_trace v (exp A * B), tilt_mul, tilt_exp, h.tilt_eq, Matrix.mul_smul,
    trace_smul, smul_eq_mul, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
    one_mul]

theorem exp_trace_pos [Nonempty I] (hA : A.IsSymm) : 0 < (exp A).trace := by
  let C := (1 / 2 : ℝ) • A
  have hC : C.IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
    exact (hA.smul _).eq
  have hp := PosDef.conjTranspose_mul_self (exp C)
    (Matrix.mulVec_injective_of_isUnit (Matrix.isUnit_exp C))
  rw [hC.exp.eq, exp_half] at hp
  exact hp.trace_pos

theorem gauge_estimate [Nonempty I] {r : ℝ} (hA : A.IsSymm) (hB : Bound B 1)
    (hs : Shift v B p) (hc : Bound (cost v A) r) :
    |(exp A * B).trace / (exp A).trace| ≤ Real.exp (r + p) := by
  have hz := exp_trace_pos hA
  have h := abs_insertion hB zero_le_one (tilt v A)
  rw [hs.tilt_trace_insert, symm_tilt hA, one_mul, abs_mul,
    abs_of_pos (Real.exp_pos _)] at h
  have h' := h.trans (pressure_cost hA (cost_symm hA _) hc)
  rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)] at h'
  rw [abs_div, abs_of_pos hz, div_le_iff₀ hz, add_comm, Real.exp_add, mul_assoc]
  exact h'

end Plaquette
