module

public import Plaquette.Direction
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Pair-angle boundary conditions. The finite torus has period 4π in this
angle. No fundamental period or sign of the finite-box curvature is presumed. -/

@[expose] public section
noncomputable section

open Matrix NormedSpace Finset
open scoped Matrix.Norms.Operator ComplexConjugate

namespace Plaquette

variable {n : ℕ}

def seam (i : Bool) : LinkField n :=
  fun e => (Complex.I / 2) * (cross i (e,false) : ℂ)

theorem seam_norm (i : Bool) (e : Bond n) : ‖seam i e‖ ≤ 1/2 := by
  unfold seam cross
  split <;> simp

theorem imaginary_seam (i : Bool) (e : Bond n) (t : ℝ) :
    conj (((t : ℂ) • seam i) e) = -(((t : ℂ) • seam i) e) := by
  have hc : conj (2:ℂ) = 2 := by rw [← one_add_one_eq_two, map_add, map_one]
  simp [seam,hc,neg_div]

theorem seam_period (i : Bool) (e : Bond n) (t : ℝ) :
    Complex.exp (((↑(t + 4*Real.pi) : ℂ) • seam i) e) =
      Complex.exp (((↑t : ℂ) • seam i) e) := by
  simp only [Pi.smul_apply,smul_eq_mul,Complex.ofReal_add,add_mul,Complex.exp_add]
  suffices Complex.exp (↑(4*Real.pi) * seam i e) = 1 by rw [this,mul_one]
  unfold seam cross
  split
  · simp only [Bool.false_eq_true,ite_false,Int.cast_one,mul_one,
      Complex.ofReal_mul, Complex.ofReal_ofNat]
    convert Complex.exp_two_pi_mul_I using 2; ring
  · simp

variable {J : Type} [Fintype J] [DecidableEq J]
  (A : Matrix J J ℝ) (T : Bond n → Matrix J J ℝ)

omit [Fintype J] [DecidableEq J] in
theorem liftR_star (B : Matrix J J ℝ) : (liftR B)ᴴ = liftR Bᵀ := by
  ext; simp

omit [Fintype J] [DecidableEq J] in
theorem gen_hermitian (h : A.IsSymm) (i : Bool) (t : ℝ) :
    (gen A T 1 ((t : ℂ) • seam i)).IsHermitian := by
  simp only [IsHermitian,gen,Pi.one_apply,one_mul,conjTranspose_add,conjTranspose_sum,
    conjTranspose_smul,liftR_star,h.eq, transpose_transpose,Complex.star_def,
    ← Complex.exp_conj,map_neg, imaginary_seam,neg_neg]
  exact congrArg _ (Finset.sum_congr rfl fun _ _ => add_comm _ _)

theorem allTrace_period (i : Bool) (t : ℝ) :
    allTrace A T ((↑(t+4*Real.pi) : ℂ) • seam i) =
      allTrace A T ((t : ℂ) • seam i) := by
  simp only [allTrace,linkTrace,gen,Pi.one_apply,one_mul,Complex.exp_neg,seam_period]

theorem allTrace_real (h : A.IsSymm) (i : Bool) (t : ℝ) :
    (allTrace A T ((t : ℂ) • seam i)).im = 0 := by
  rw [allTrace,linkTrace,liftR_one,mul_one,← Complex.conj_eq_iff_im,← Complex.star_def,
    ← trace_conjTranspose,(gen_hermitian A T h i t).exp.eq]

theorem allTrace_pos [Nonempty J] (h : A.IsSymm) (i : Bool) (t : ℝ) :
    0 < (allTrace A T ((t : ℂ) • seam i)).re := by
  let M := gen A T 1 ((t : ℂ) • seam i)
  have hs : (dbl M).IsSymm := by
    rw [IsSymm,dbl_star]
    exact congrArg dbl (gen_hermitian A T h i t).eq
  have hp := exp_trace_pos hs
  rw [← dbl_exp,dbl_trace] at hp
  rw [allTrace,linkTrace,liftR_one,mul_one]
  exact pos_of_mul_pos_right hp (by norm_num)

def twistedTrace (i : Bool) (z : ℂ) : ℂ := allTrace A T (z • seam i)

theorem twistedTrace_holo (i : Bool) : Differentiable ℂ (twistedTrace A T i) :=
  (allTrace_holo A T).comp ((differentiable_id (𝕜 := ℂ) (E := ℂ)).smul_const (seam i))

theorem twistedTrace_even (h : A.IsSymm) (i : Bool) (z : ℂ) :
    twistedTrace A T i (-z) = twistedTrace A T i z := by
  rw [twistedTrace,twistedTrace,neg_smul,allTrace_even A T h]

theorem first_zero (h : A.IsSymm) (i : Bool) : deriv (twistedTrace A T i) 0 = 0 := by
  let f := twistedTrace A T i
  have hd := ((twistedTrace_holo A T i) 0).hasDerivAt
  have hc := hd.comp_of_eq (0 : ℂ) (hasDerivAt_id' (0 : ℂ)).neg (by simp)
  have hf : f ∘ (-(fun z : ℂ => z)) = f := funext fun z => twistedTrace_even A T h i z
  change HasDerivAt (f ∘ (-(fun z : ℂ => z))) _ _ at hc
  rw [hf,mul_neg_one] at hc
  exact neg_eq_self.mp (hc.unique hd)

section Physical

variable {P I E : Type} [Fintype P] [DecidableEq P] [Fintype I] [Fintype E]
  (c : Cell P I E) (n : ℕ) (k : Option ℕ) (β : ℝ) (i : Bool)

def phaseZ (z : ℂ) : ℂ := twistedTrace (localGen c k β n) (edgeGen c k β) i z

def free (t : ℝ) : ℝ := (-β⁻¹) * Real.log (phaseZ c n k β i t).re

def stiffness : ℝ := deriv (deriv (free c n k β i)) 0

theorem phaseZ_zero : phaseZ c n k β i 0 = (Z k (H c n) β : ℂ) := by
  rw [phaseZ,twistedTrace,zero_smul,allTrace_zero,physical_gen,Z]

theorem phaseZ_holo : Differentiable ℂ (phaseZ c n k β i) :=
  twistedTrace_holo _ _ _

theorem phaseZ_real (t : ℝ) : (phaseZ c n k β i t).im = 0 :=
  allTrace_real _ _ (localGen_symm c k β n) _ _

theorem free_period (t : ℝ) : free c n k β i (t + 4 * Real.pi) = free c n k β i t := by
  unfold free phaseZ twistedTrace
  rw [allTrace_period]

theorem phaseZ_pos (hk : valid (Mode n P) k) (t : ℝ) : 0 < (phaseZ c n k β i t).re := by
  let := sector_nonempty hk
  exact allTrace_pos _ _ (localGen_symm c k β n) _ _

theorem free_deriv (hk : valid (Mode n P) k) (t : ℝ) :
    HasDerivAt (free c n k β i) ((-β⁻¹) *
      ((deriv (phaseZ c n k β i) t).re / (phaseZ c n k β i t).re)) t :=
  (((phaseZ_holo c n k β i t).hasDerivAt.real_of_complex).log
    (phaseZ_pos c n k β i hk t).ne').const_mul _

theorem free_second (hk : valid (Mode n P) k) :
    HasDerivAt (deriv (free c n k β i))
      ((-β⁻¹) * ((deriv (deriv (phaseZ c n k β i)) 0).re / Z k (H c n) β)) 0 := by
  have h := phaseZ_holo c n k β i
  have hf : deriv (free c n k β i) = fun t : ℝ => (-β⁻¹) *
      ((deriv (phaseZ c n k β i) t).re / (phaseZ c n k β i t).re) :=
    funext fun t => (free_deriv c n k β i hk t).deriv
  have h₁ : deriv (phaseZ c n k β i) 0 = 0 :=
    first_zero _ _ (localGen_symm c k β n) _
  have h₂ := ((h.deriv (↑(0 : ℝ))).hasDerivAt.real_of_complex.fun_div
    (h (↑(0 : ℝ))).hasDerivAt.real_of_complex (phaseZ_pos c n k β i hk 0).ne').const_mul (-β⁻¹)
  rw [hf]
  simp only [Complex.ofReal_zero,phaseZ_zero,Complex.ofReal_re,h₁,Complex.zero_re,
    mul_zero,sub_zero] at h₂
  have hz := Z_pos c hk β
  convert h₂ using 1
  field_simp

theorem stiffness_eq (hk : valid (Mode n P) k) :
    stiffness c n k β i =
      (-β⁻¹) * ((deriv (deriv (phaseZ c n k β i)) 0).re / Z k (H c n) β) :=
  (free_second c n k β i hk).deriv

end Physical
end Plaquette
