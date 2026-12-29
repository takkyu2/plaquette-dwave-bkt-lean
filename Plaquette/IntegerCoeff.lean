module

public import Plaquette.FilterBound
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Characters of vector-valued integer currents, in electron normalization. -/
@[expose] public section
noncomputable section
open Finset Filter Topology
namespace Plaquette
namespace Harmonic


variable {E : Type} [Fintype E]

abbrev Freq (E : Type) := E → ℤ

def phase (m : Freq E) (z : E → ℂ) := ∑ e, z e * (m e : ℂ)

def irot (x : E → ℝ) : E → ℂ := fun e => x e * Complex.I

def relative (k i : Freq E) (x : E → ℝ) :=
  Complex.exp (phase i (irot x) - phase k (irot x))

theorem phase_zero (m : Freq E) : phase m 0 = 0 := by simp [phase]

theorem phase_plus (m : Freq E) (z w : E → ℂ) :
    phase m (z+w) = phase m z + phase m w := by
  simp only [phase,Pi.add_apply,add_mul,sum_add_distrib]

theorem phase_add (m n : Freq E) (z : E → ℂ) :
    phase (m+n) z = phase m z + phase n z := by
  simp only [phase,Pi.add_apply,Int.cast_add,mul_add,sum_add_distrib]

theorem phase_im (m : Freq E) (x : E → ℝ) : (phase m (irot x)).re = 0 := by
  simp [phase,irot,Complex.re_sum,Complex.mul_re]

theorem characters (k : Freq E) : Characters (relative k) where
  add i x y := by
    have he : irot (x+y) = irot x + irot y := by ext e; simp [irot,add_mul]
    simp only [relative,he,phase_plus,← Complex.exp_add]
    congr 1
    ring
  unit i x := by simp [relative,Complex.norm_exp,phase_im]
  start i := by simp [relative,phase,irot]

theorem apart (k i : Freq E) (h : i ≠ k) : ∃ u, relative k i u = -1 := by
  classical
  obtain ⟨e,he⟩ := Function.ne_iff.mp h
  let r := (i e:ℝ) - (k e:ℝ)
  have hr : r ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast he)
  let x : E → ℝ := fun j => if e = j then Real.pi / r else 0
  have hv (m : Freq E) : phase m (irot x) = (↑(Real.pi / r) * Complex.I) * (m e:ℂ) := by
    unfold phase
    rw [sum_eq_single_of_mem e (mem_univ _) (fun j _ hj => by simp [irot,x,Ne.symm hj])]
    simp [irot,x]
  refine ⟨x,?_⟩
  rw [relative,hv,hv,← mul_sub]
  have h₁ : ((i e:ℂ) - k e) = (r:ℂ) := by simp [r]
  rw [h₁,Complex.ofReal_div,mul_right_comm,div_mul_cancel₀ _ (by exact_mod_cast hr)]
  exact Complex.exp_pi_mul_I

def Laurent (F : (E → ℂ) → ℂ) (a : Freq E → ℂ) : Prop :=
  ∀ z, HasSum (fun i => Complex.exp (phase i z) * a i) (F z)

variable {F : (E → ℂ) → ℂ} {a : Freq E → ℂ}

theorem Laurent.slice (h : Laurent F a) (z : E → ℂ) (k : Freq E) (x : E → ℝ) :
    HasSum (fun i => relative k i x * (Complex.exp (phase i z) * a i))
      (Complex.exp (-phase k (irot x)) * F (z+irot x)) := by
  refine ((h _).mul_left _).congr_fun (fun i => ?_)
  rw [phase_plus,relative,← mul_assoc,← mul_assoc,← Complex.exp_add,← Complex.exp_add]
  ring_nf

theorem Laurent.estimate (h : Laurent F a) (z : E → ℂ) (k : Freq E)
    {M : ℝ} (hb : ∀ x, ‖F (z + irot x)‖ ≤ M) :
    Real.exp (phase k z).re * ‖a k‖ ≤ M := by
  rw [← Complex.norm_exp,← norm_mul]
  refine pick (characters k) ⟨(h z).summable,?_⟩ k (by simp [relative]) (apart k)
  intro x
  rw [(h.slice z k x).tsum_eq,norm_mul,Complex.norm_exp,Complex.neg_re,phase_im,
    neg_zero,Real.exp_zero,one_mul]
  exact hb x

theorem Laurent.unique {b : Freq E → ℂ} (h : Laurent F a) (k : Laurent F b) : a = b := by
  have hu : Laurent (fun _ => 0) (a-b) := by
    intro z
    simpa only [Pi.sub_apply,mul_sub,sub_self] using (h z).sub (k z)
  funext i
  have ht := hu.estimate 0 i (M:=0) (by simp)
  simpa [phase_zero,sub_eq_zero] using ht

end Harmonic
end Plaquette
