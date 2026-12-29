module

public import Plaquette.Gauge
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! A complex perturbation of a signed real symmetric matrix.
The realification identities are adapted from QXY/RealBoard. -/

@[expose] public section
noncomputable section

open Matrix Finset NormedSpace
open scoped Matrix.Norms.Operator

namespace Plaquette
variable {I : Type}

abbrev CM (I : Type) := Matrix I I ℂ

def liftR (A : Matrix I I ℝ) : CM I := A.map Complex.ofReal

def dbl (A : CM I) : Matrix (I × Bool) (I × Bool) ℝ :=
  Matrix.of fun i j => if i.2 = j.2 then (A i.1 j.1).re
    else if i.2 then (A i.1 j.1).im else -(A i.1 j.1).im

@[simp] theorem liftR_apply (A : Matrix I I ℝ) (i j : I) : liftR A i j = (A i j : ℂ) := rfl

theorem dbl_add (A B : CM I) : dbl (A+B) = dbl A + dbl B := by
  ext ⟨i,b⟩ ⟨j,d⟩
  cases b <;> cases d <;> simp [dbl,add_comm]

theorem dbl_sum {α : Type} (s : Finset α) (f : α → CM I) :
    dbl (∑ a ∈ s, f a) = ∑ a ∈ s, dbl (f a) := by
  ext ⟨i,b⟩ ⟨j,d⟩
  cases b <;> cases d <;> simp [dbl, Matrix.sum_apply, ← sum_neg_distrib]

theorem dbl_one [DecidableEq I] : dbl (1 : CM I) = 1 := by
  ext ⟨i,b⟩ ⟨j,d⟩
  cases b <;> cases d <;> by_cases h : i = j <;> simp [dbl, Matrix.one_apply, h]

theorem dbl_star (A : CM I) : (dbl A)ᵀ = dbl Aᴴ := by
  ext ⟨i,b⟩ ⟨j,d⟩
  cases b <;> cases d <;> simp [dbl]

theorem dbl_symm {A : Matrix I I ℝ} (h : A.IsSymm) : (dbl (liftR A)).IsSymm := by
  rw [IsSymm, dbl_star]
  congr 1
  ext i j
  have e : A j i = A i j := congrFun (congrFun h.eq i) j
  simp [e]

variable [Fintype I]

theorem dbl_mul (A B : CM I) : dbl (A*B) = dbl A * dbl B := by
  ext ⟨i,b⟩ ⟨j,d⟩
  cases b <;> cases d <;>
    simp only [dbl, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool,
      Bool.false_eq_true, Bool.true_eq_false, ite_true, ite_false, Complex.re_sum, Complex.im_sum,
      Complex.mul_re, Complex.mul_im, ← sum_neg_distrib] <;>
    refine sum_congr rfl fun _ _ => ?_ <;> ring

theorem dbl_trace (A : CM I) : (dbl A).trace = 2 * A.trace.re := by
  rw [trace, trace, Fintype.sum_prod_type, Complex.re_sum, mul_sum]
  exact sum_congr rfl fun i _ => by simp [dbl, two_mul]

theorem liftR_trace (A : Matrix I I ℝ) : (liftR A).trace = (A.trace : ℂ) := by
  simp [Matrix.trace]

theorem liftR_mul (A B : Matrix I I ℝ) : liftR (A*B) = liftR A * liftR B := by
  ext
  simp [Matrix.mul_apply]

omit [Fintype I] in
theorem liftR_add (A B : Matrix I I ℝ) : liftR (A+B) = liftR A + liftR B := by ext; simp

omit [Fintype I] in
theorem liftR_sum {α : Type} (s : Finset α) (f : α → Matrix I I ℝ) :
    liftR (∑ a ∈ s, f a) = ∑ a ∈ s, liftR (f a) := by
  ext; simp [Matrix.sum_apply]

variable {A : Matrix I I ℝ} {r : ℝ}

theorem Bound.dbl (h : Bound A r) (z : ℂ) :
    Bound (Plaquette.dbl (z • liftR A)) ((|z.re| + |z.im|) * r) := by
  have val (i j : I) (b d : Bool) :
      |Plaquette.dbl (z • liftR A) (i,b) (j,d)| =
        (if b = d then |z.re| else |z.im|) * |A i j| := by
    cases b <;> cases d <;> simp [Plaquette.dbl, abs_mul]
  constructor
  · rintro ⟨i,b⟩
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, val]
    cases b <;> simp only [Bool.true_eq_false, Bool.false_eq_true, ite_true, ite_false,
      ← add_mul, ← Finset.mul_sum] <;>
      simpa only [add_comm |z.im|] using
        mul_le_mul_of_nonneg_left (h.1 i) (by positivity : 0 ≤ |z.re| + |z.im|)
  · rintro ⟨j,d⟩
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, val]
    cases d <;> simp only [Bool.true_eq_false, Bool.false_eq_true, ite_true, ite_false,
      ← add_mul, ← Finset.mul_sum] <;>
      simpa only [add_comm |z.im|] using
        mul_le_mul_of_nonneg_left (h.2 j) (by positivity : 0 ≤ |z.re| + |z.im|)

theorem Bound.dbl_norm (h : Bound A r) (hr : 0 ≤ r) (z : ℂ) :
    Bound (Plaquette.dbl (z • liftR A)) (2 * ‖z‖ * r) := by
  refine (h.dbl z).mono (mul_le_mul_of_nonneg_right ?_ hr)
  rw [two_mul]
  exact add_le_add (Complex.abs_re_le_norm z) (Complex.abs_im_le_norm z)

theorem Bound.symmPart (h : Bound A r) : Bound (symmPart A) r := by
  refine ((h.smul (1/2)).add (h.transpose.smul (1/2))).mono ?_
  rw [abs_of_pos (by norm_num : (0:ℝ)<1/2)]
  linarith

variable [DecidableEq I]

theorem dbl_pow (A : CM I) (k : ℕ) : dbl (A^k) = dbl A ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, dbl_one]
  | succ k h => rw [pow_succ, pow_succ, dbl_mul, h]

theorem exp_series_entry {K : Type} [RCLike K] (B : Matrix I I K) (i j : I) :
    HasSum (fun k : ℕ => (k.factorial : ℝ)⁻¹ • (B ^ k) i j) (exp B i j) :=
  (exp_series_hasSum_exp' (𝕂 := ℝ) B).map (entryLinearMap ℝ K i j)
    (continuous_id.matrix_elem i j)

theorem dbl_exp (A : CM I) : dbl (exp A) = exp (dbl A) := by
  ext ⟨i,b⟩ ⟨j,d⟩
  refine HasSum.unique ?_ (exp_series_entry (dbl A) (i,b) (j,d))
  have e := exp_series_entry A i j
  simp_rw [← dbl_pow]
  cases b <;> cases d
  · simpa [dbl] using Complex.reCLM.hasSum e
  · simpa [dbl] using (Complex.imCLM.hasSum e).neg
  · simpa [dbl] using Complex.imCLM.hasSum e
  · simpa [dbl] using Complex.reCLM.hasSum e

theorem liftR_pow (A : Matrix I I ℝ) (k : ℕ) : liftR (A^k) = (liftR A)^k := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero]
    ext i j; by_cases h : i = j <;> simp [Matrix.one_apply,h]
  | succ k h => rw [pow_succ, pow_succ, liftR_mul, h]

theorem liftR_exp (A : Matrix I I ℝ) : liftR (exp A) = exp (liftR A) := by
  ext i j
  refine HasSum.unique ?_ (exp_series_entry (liftR A) i j)
  simpa [← liftR_pow, Complex.real_smul] using Complex.ofRealCLM.hasSum (exp_series_entry A i j)

omit [Fintype I] [DecidableEq I] in
theorem symmPart_add_symm (h : A.IsSymm) (B : Matrix I I ℝ) :
    symmPart (A+B) = A + symmPart B := by
  rw [symmPart, transpose_add, h.eq, smul_add, smul_add, add_add_add_comm, ← add_smul,
    show (1/2 : ℝ)+1/2=1 by norm_num, one_smul]
  rfl

omit [Fintype I] [DecidableEq I] in
theorem symmPart_symm (A : Matrix I I ℝ) : (symmPart A).IsSymm := by
  rw [IsSymm, symmPart, transpose_add, transpose_smul, transpose_smul, transpose_transpose,
    add_comm]

theorem perturbed_pressure [Nonempty I] (hA : A.IsSymm) {B : Matrix I I ℝ} (hB : Bound B 1)
    {C : CM I} (hC : (exp (dbl (liftR A) + symmPart (dbl C))).trace ≤
      Real.exp r * (exp (dbl (liftR A))).trace) :
    ‖(exp (liftR A + C) * liftR B).trace‖ ≤ 2 * Real.exp r * (exp A).trace := by
  let Z := (exp (liftR A + C) * liftR B).trace
  have aux (z : ℂ) (hz : |z.re| + |z.im| = 1) :
      |(z * Z).re| ≤ Real.exp r * (exp A).trace := by
    have hb := hB.dbl z
    rw [hz, one_mul] at hb
    have h := abs_insertion hb zero_le_one (dbl (liftR A + C))
    rw [← dbl_exp, ← dbl_mul, Matrix.mul_smul, dbl_trace, trace_smul, smul_eq_mul, one_mul,
      dbl_add, symmPart_add_symm (dbl_symm hA), abs_mul, abs_of_pos
        (by norm_num : (0:ℝ)<2)] at h
    have k := h.trans hC
    rw [← dbl_exp, dbl_trace, ← liftR_exp, liftR_trace, Complex.ofReal_re] at k
    unfold Z
    linarith
  have hr := aux 1 (by simp)
  have hi := aux Complex.I (by simp)
  simp [Complex.mul_re] at hr hi
  change ‖Z‖ ≤ _
  exact (Complex.norm_le_abs_re_add_abs_im Z).trans (by linarith)

end Plaquette
