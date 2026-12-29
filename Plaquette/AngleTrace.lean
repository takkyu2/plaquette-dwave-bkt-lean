module

public import Plaquette.Rotor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The symmetric part of the exponent and the actual electronic
partition function at nonzero twist. -/
@[expose] public section
noncomputable section
open Matrix Finset NormedSpace
namespace Plaquette
namespace Flux
open Tensor
set_option synthInstance.maxSize 4096

theorem norm_trace {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] (A : CM ι) :
    ‖(exp A).trace‖ ≤ (exp (symmPart (dbl A))).trace := by
  let Z := (exp A).trace
  have aux (z : ℂ) (hz : |z.re| + |z.im| = 1) :
      2 * |(z * Z).re| ≤ (exp (symmPart (dbl A))).trace := by
    have hb := (Bound.one (J := ι)).dbl z
    rw [hz, one_mul,liftR_one] at hb
    have h := abs_insertion hb zero_le_one (dbl A)
    rw [← dbl_exp, ← dbl_mul, Matrix.mul_smul,mul_one,dbl_trace,trace_smul,smul_eq_mul,
      one_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at h
    exact h
  have hr := aux 1 (by simp)
  have hi := aux Complex.I (by simp)
  simp [Complex.mul_re] at hr hi
  exact (Complex.norm_le_abs_re_add_abs_im Z).trans (by linarith)

variable {n : ℕ} {P I E : Type} [Fintype P] [DecidableEq P] [Fintype I] [Fintype E]
  (c : Cell P I E)

def axis (i : Bool) (t : ℝ) (e : Bond n) :=
  rotor (block none (transfer c e)) (weight i e) t

def home (n : ℕ) := dbl (liftR (block none (∑ x : Site n, onsite c x)))

def tilted (n : ℕ) (i : Bool) (z : ℂ) :=
  home c n + ∑ e : Bond n, bias (block none (transfer c e)) (weight i e) z

def shell (n : ℕ) (i : Bool) (t s : ℝ) :=
  home c n + ∑ e : Bond n, Real.cosh (s*weight i e) • axis c i t e

def realH (n : ℕ) (i : Bool) (t : ℝ) :=
  home c n + ∑ e : Bond n, axis c i t e

def realZ (n : ℕ) (β : ℝ) (i : Bool) (t : ℝ) := (phaseZ c n none β i t).re

variable (n : ℕ) (β : ℝ) (i : Bool)

omit [Fintype E] in
theorem symm_home : (home c n).IsSymm := by
  apply dbl_symm
  exact block_symm _ (symm_sum _ _ fun _ => IsSymm.add
    (symm_sum _ _ fun _ => siteTerm_symm _ _ _ _) (symm_sum _ _ fun _ => both_symm _))

theorem symm_real (t : ℝ) : (realH c n i t).IsSymm :=
  (symm_home _ _).add (symm_sum _ _ fun _ => rotor_symmetric _ _ _)

theorem symm_shell (t s : ℝ) : (shell c n i t s).IsSymm :=
  (symm_home _ _).add (symm_sum _ _ fun _ => (rotor_symmetric _ _ _).smul _)

theorem init (z : ℂ) :
    dbl (gen (localGen c none β n) (edgeGen c none β) 1 (wire i z)) =
      (-β) • tilted c n i z := by
  simp only [gen,localGen,edgeGen,dbl_add,dbl_sum,dbl_scale,dbl_real,transpose_smul,
    Pi.one_apply,one_mul,tilted,home,bias,oriented,wire,smul_add,smul_sum]

theorem even (z : ℂ) : symmPart (tilted c n i z) = shell c n i z.re z.im := by
  simp only [tilted,symmPart_add_symm (symm_home c n),even_sum,cosh_bias,shell,axis]

theorem at_real (t : ℝ) : tilted c n i t = realH c n i t := by
  simp only [tilted,physical_bias,realH,axis]

theorem logtrace (t : ℝ) :
    (exp ((-β) • realH c n i t)).trace = 2 * realZ c n β i t := by
  rw [← at_real,← init,← dbl_exp,dbl_trace,spread]; rfl

theorem majorant (z : ℂ) :
    ‖phaseZ c n none β i z‖ ≤ (exp ((-β) • shell c n i z.re z.im)).trace := by
  let : Nonempty (States P n none) := ⟨∅, Or.inl rfl⟩
  rw [← spread]
  refine (norm_trace _).trans_eq ?_
  rw [init,even_scale,even]

end Flux
end Plaquette
