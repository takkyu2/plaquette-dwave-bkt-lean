module

public import Plaquette.LightUnit
public import Plaquette.Struts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Real Fourier pairs, translation by a spike, and orthogonality without a choice of independent modes. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Crystal
namespace Light
open Filter Topology Real

open scoped ComplexConjugate
set_option synthInstance.maxSize 4096
variable {n d : ℕ}

def phase (k x : Grid n d) : Cycle d := ∑ a, k a*x a
def wave (k : Grid n d) (b : Bool) (x : Grid n d) :=
  if b then S (phase k x) else C (phase k x)
def speed (k : Grid n d) := (∑ a, C (k a))/(n:ℝ)

theorem phase_symm (k x : Grid n d) : phase k x = phase x k :=
  sum_congr rfl (fun _ _ => mul_comm _ _)
theorem phase_add (k x y : Grid n d) : phase k (x+y) = phase k x + phase k y := by
  simp only [phase,Pi.add_apply,mul_add,sum_add_distrib]
theorem phase_sub (k x y : Grid n d) : phase k (x-y) = phase k x - phase k y := by
  simp only [phase,Pi.sub_apply,mul_sub,sum_sub_distrib]
@[simp] theorem phase_zero (k : Grid n d) : phase k 0 = 0 := by simp [phase]
@[simp] theorem zero_phase (k : Grid n d) : phase 0 k = 0 := by simp [phase]

theorem phase_step (k : Grid n d) (a : Fin n) (x : Grid n d) :
    phase k (step a x) = phase k x + k a := by
  have he (j : Fin n) : k j * step a x j = k j * x j + if j = a then k j else 0 := by
    by_cases h : j = a <;> simp [step,h,mul_add]
  simp [phase,he,sum_add_distrib]

theorem phase_back (k : Grid n d) (a : Fin n) (x : Grid n d) :
    phase k (previous a x) = phase k x - k a := by
  rw [eq_sub_iff_add_eq,← phase_step,step_previous]

theorem wave_bound (k : Grid n d) (b : Bool) (x : Grid n d) : |wave k b x| ≤ 1 := by
  cases b
  · exact abs_C _
  · exact abs_S _

theorem wave_pair (k x y : Grid n d) :
    ∑ b, wave k b x * wave k b y = C (phase k (x-y)) := by
  simp [wave,phase_sub,C_sub,add_comm]

theorem wave_norm (k x : Grid n d) : ∑ b, wave k b x ^ 2 = 1 := by
  simp only [sq,wave_pair,sub_self,phase_zero,C_zero]

theorem wave_edge (k x : Grid n d) (a : Fin n) :
    ∑ b, wave k b x * wave k b (step a x) = C (k a) := by
  rw [wave_pair,phase_sub,phase_step,sub_add_cancel_left,C_neg]

theorem character_sum (k : Grid n d) :
    ∑ x, e (phase k x) = if k = 0 then (Fintype.card (Grid n d):ℂ) else 0 := by
  by_cases h : k = 0
  · simp [h]
  rw [ite_eq_right h]
  obtain ⟨a,ha⟩ : ∃ a, k a ≠ 0 := by
    by_contra! hh;exact h (funext hh)
  have ht : e (k a) ≠ 1 := by rw [← e_zero (d:=d)]; exact e_inj.ne ha
  have hs : ∑ x, e (phase k (step a x)) = ∑ x, e (phase k x) :=
    Equiv.sum_comp (advance a d) (fun x => e (phase k x))
  simp only [phase_step,e_add,← sum_mul] at hs
  exact (mul_eq_zero.mp (show (∑ x, e (phase k x))*(e (k a)-1) = 0 by
    rw [mul_sub,hs,mul_one,sub_self])).resolve_right (sub_ne_zero.mpr ht)

theorem sum_C (k : Grid n d) :
    ∑ x, C (phase k x) = if k = 0 then (Fintype.card (Grid n d):ℝ) else 0 := by
  have he := congrArg Complex.re (character_sum k)
  rw [Complex.re_sum] at he
  split_ifs at * <;> simpa only [C,Complex.natCast_re,Complex.zero_re] using he

theorem sum_S (k : Grid n d) : ∑ x, S (phase k x) = 0 := by
  have he := congrArg Complex.im (character_sum k)
  rw [Complex.im_sum] at he
  split_ifs at he <;> simpa only [S,Complex.natCast_im,Complex.zero_im] using he

theorem ortho (x y : Grid n d) :
    ∑ k, ∑ b, wave k b x * wave k b y =
      if x = y then (Fintype.card (Grid n d):ℝ) else 0 := by
  simp only [wave_pair,phase_symm _ (x-y),sum_C,sub_eq_zero]


end Light
end Crystal
end Plaquette
