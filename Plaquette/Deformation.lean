module

public import Plaquette.ComplexBounds
public import Plaquette.Estimate
public import Plaquette.Families
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! Edge fugacities and complex link fields in the electronic Gibbs trace.
Both orientations use the same fugacity and opposite exponents. -/

@[expose] public section
noncomputable section

open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator

namespace Plaquette

@[simp] theorem liftR_one {J : Type} [DecidableEq J] :
    liftR (1 : Matrix J J ℝ) = 1 := by
  ext i j
  by_cases h : i = j <;> simp [Matrix.one_apply,h]

theorem Bound.one {J : Type} [Fintype J] [DecidableEq J] :
    Bound (1 : Matrix J J ℝ) 1 := by
  simp [Bound,Matrix.one_apply,apply_ite (abs : ℝ → ℝ)]

variable {J : Type} {n : ℕ}

abbrev LinkField (n : ℕ) := Bond n → ℂ

def mask (s : Finset (Bond n)) : LinkField n := fun e => if e ∈ s then 1 else 0

@[simp] theorem mask_univ : mask (univ : Finset (Bond n)) = 1 := by ext; simp [mask]

def gen (A : Matrix J J ℝ) (T : Bond n → Matrix J J ℝ) (w a : LinkField n) : CM J :=
  liftR A + ∑ e, ((w e * Complex.exp (a e)) • liftR (T e) +
    (w e * Complex.exp (-a e)) • liftR (T e)ᵀ)

def untwisted (A : Matrix J J ℝ) (T : Bond n → Matrix J J ℝ) : Matrix J J ℝ :=
  A + ∑ e, (T e + (T e)ᵀ)

variable (A : Matrix J J ℝ) (T : Bond n → Matrix J J ℝ)

theorem gen_zero : gen A T 1 0 = liftR (untwisted A T) := by
  simp only [gen,untwisted,liftR_add,liftR_sum,Pi.one_apply,Pi.zero_apply,
    neg_zero, Complex.exp_zero,one_mul,one_smul]

theorem gen_eq (w a b : LinkField n) (h : ∀ e, w e ≠ 0 → a e = b e) :
    gen A T w a = gen A T w b := by
  unfold gen
  refine congrArg _ (Finset.sum_congr rfl fun e _ => ?_)
  by_cases hw : w e = 0
  · simp [hw]
  · rw [h e hw]

theorem gen_transpose (h : A.IsSymm) (w a : LinkField n) :
    (gen A T w a)ᵀ = gen A T w (-a) := by
  have e (M : Matrix J J ℝ) : (liftR M)ᵀ = liftR (Mᵀ) := rfl
  simp only [gen, transpose_add,transpose_sum,transpose_smul,e, h.eq, transpose_transpose,
    Pi.neg_apply,neg_neg]
  exact congrArg _ (Finset.sum_congr rfl fun _ _ => add_comm _ _)

variable [Fintype J] [DecidableEq J] (B : Matrix J J ℝ)

def linkTrace (w a : LinkField n) : ℂ := (exp (gen A T w a) * liftR B).trace

def allTrace (a : LinkField n) : ℂ := linkTrace A T 1 1 a

theorem linkTrace_zero :
    linkTrace A T B 1 0 = ((exp (untwisted A T)*B).trace : ℂ) := by
  rw [linkTrace,gen_zero,← liftR_exp,← liftR_mul,liftR_trace]

theorem allTrace_zero : allTrace A T 0 = ((exp (untwisted A T)).trace : ℂ) := by
  rw [allTrace,linkTrace_zero,mul_one]

theorem allTrace_even (h : A.IsSymm) (a : LinkField n) :
    allTrace A T (-a) = allTrace A T a := by
  simp only [allTrace,linkTrace,liftR_one,mul_one,← gen_transpose A T h,
    Matrix.exp_transpose,trace_transpose]

theorem linkTrace_holo {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {w a : F → LinkField n} (hw : Differentiable ℂ w) (ha : Differentiable ℂ a) :
    Differentiable ℂ (fun z => linkTrace A T B (w z) (a z)) := by
  have hG : Differentiable ℂ (fun z => gen A T (w z) (a z)) := by
    refine (differentiable_const _).add (Differentiable.fun_sum ?_)
    intro e _
    have hu := (differentiable_apply e).comp hw
    have hv := (differentiable_apply e).comp ha
    exact ((hu.mul hv.cexp).smul (differentiable_const _)).add
      ((hu.mul hv.neg.cexp).smul (differentiable_const _))
  have he : Differentiable ℂ (exp : CM J → CM J) :=
    fun M => (exp_analytic (𝕂 := ℂ) M).differentiableAt
  exact (traceLinearMap J ℂ ℂ).toContinuousLinearMap.differentiable.comp
    ((he.comp hG).mul (differentiable_const (liftR B)))

theorem allTrace_holo : Differentiable ℂ (allTrace A T) :=
  linkTrace_holo A T 1 (differentiable_const 1) differentiable_id

section Microscopic

abbrev States (P : Type) (n : ℕ) (k : Option ℕ) := Sector (Mode n P) k
abbrev RealOp (P : Type) (n : ℕ) (k : Option ℕ) := Matrix (States P n k) (States P n k) ℝ

variable {P I E : Type} [Fintype P] [DecidableEq P] [Fintype I] [Fintype E]
  (c : Cell P I E) (k : Option ℕ) (β : ℝ)

def localGen (n : ℕ) : RealOp P n k :=
  (-β) • block k (∑ x : Site n, onsite c x)

def edgeGen (e : Bond n) : RealOp P n k :=
  (-β) • block k (transfer c e)

theorem physical_gen (n : ℕ) :
    untwisted (localGen c k β n) (edgeGen c k β) = (-β) • block k (H c n) := by
  ext i j
  simp only [untwisted,localGen,edgeGen,H,block,both,Matrix.sum_apply,
    Matrix.add_apply,Matrix.smul_apply,Matrix.transpose_apply,Matrix.submatrix_apply,
    smul_eq_mul,mul_add,Finset.mul_sum]

omit [Fintype E] in
theorem localGen_symm (n : ℕ) : (localGen c k β n).IsSymm := by
  refine (block_symm k (symm_sum _ _ (fun x => ?_))).smul _
  exact IsSymm.add (symm_sum _ _ (fun _ => siteTerm_symm _ _ _ _))
    (symm_sum _ _ (fun _ => both_symm _))

omit [Fintype I] in
theorem edgeGen_bound (hβ : 0 ≤ β) (e : Bond n) :
    Bound (edgeGen c k β e) (2 * (β * budget c)) := by
  refine (((transfer_bound c e).restrict (e := (Subtype.val : States P n k → _))
    Subtype.val_injective).smul (-β)).mono ?_
  rw [abs_neg,abs_of_nonneg hβ]
  exact le_of_eq (by ring)

end Microscopic
end Plaquette
