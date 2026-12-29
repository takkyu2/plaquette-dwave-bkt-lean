module

public import Plaquette.EntireStrip
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A spread twist acts in each number sector with the same quadratic cost. There is no ensemble comparison. -/
@[expose] public section
noncomputable section
open Finset Filter Topology
namespace Plaquette
namespace Harmonic


open Matrix NormedSpace Flux
set_option synthInstance.maxSize 4096

variable {P I E : Type} [Fintype P] [DecidableEq P] [Fintype I] [Fintype E]
  (c : Cell P I E) (n : ℕ) (k : Option ℕ) (β : ℝ) (i : Bool)

def bare := 8 * (β * budget c)

def lamp (t : ℝ) (e : Bond n) := rotor (edgeGen c k β e) (weight i e) t

def realBox (t : ℝ) :=
  dbl (liftR (localGen c k β n)) + ∑ e : Bond n, lamp c n k β i t e

def outerBox (t s : ℝ) :=
  dbl (liftR (localGen c k β n)) +
    ∑ e : Bond n, Real.cosh (s*weight i e) • lamp c n k β i t e

theorem sym_realBox (t : ℝ) : (realBox c n k β i t).IsSymm :=
  (dbl_symm (localGen_symm c k β n)).add (symm_sum _ _ fun _ => rotor_symmetric _ _ _)

theorem sym_outerBox (t s : ℝ) : (outerBox c n k β i t s).IsSymm :=
  (dbl_symm (localGen_symm c k β n)).add
    (symm_sum _ _ fun _ => (rotor_symmetric _ _ _).smul _)

theorem outer_symmetric (z : ℂ) :
    symmPart (dbl (gen (localGen c k β n) (edgeGen c k β) 1 (wire i z))) =
      outerBox c n k β i z.re z.im := by
  simp only [gen,dbl_add,dbl_sum,Pi.one_apply,one_mul,symmPart_add_symm
    (dbl_symm (localGen_symm c k β n)),even_sum]
  exact congrArg _ (sum_congr rfl fun e _ =>
    cosh_bias (edgeGen c k β e) (weight i e) z)

theorem real_box_trace (t : ℝ) :
    (exp (realBox c n k β i t)).trace = 2 * amount c n k β i t := by
  rw [amount,← spread,← dbl_trace,dbl_exp]
  suffices realBox c n k β i t =
      dbl (gen (localGen c k β n) (edgeGen c k β) 1 (wire i t)) by rw [this]
  simp only [gen,dbl_add,dbl_sum,Pi.one_apply,one_mul,realBox]
  exact congrArg _ (sum_congr rfl fun e _ =>
    (physical_bias (edgeGen c k β e) (weight i e) t).symm)

omit [Fintype I] in
theorem lamp_bound (hβ : 0 ≤ β) (t : ℝ) (e : Bond n) :
    Bound (lamp c n k β i t e) (bare c β) := by
  have hh := (edgeGen_bound c k β hβ e).dbl_norm
    (by have := budget_nonneg c; positivity) (Complex.exp (angle (weight i e) t))
  have h : ‖Complex.exp (angle (weight i e) t)‖ = 1 := by simp [angle,Complex.norm_exp]
  rw [h] at hh
  exact (hh.add hh.transpose).mono (by unfold bare; linarith)

omit [Fintype I] in
theorem wire_bound (hβ : 0 ≤ β) (t s : ℝ) (u : Bond n → ℝ)
    (hu : ∀ e, |u e| ≤ (s*weight i e)^2) :
    Bound (∑ e, u e • lamp c n k β i t e) (s^2/2 * bare c β) := by
  have hp : 0 ≤ bare c β := by have := budget_nonneg c; unfold bare; positivity
  refine (Bound.sum (d:=univ) (fun e _ => (lamp_bound c n k β i hβ t e).smul (u e))).mono ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right ((sum_le_sum (fun e _ => hu e)).trans (weight_total s i n)) hp

end Harmonic
end Plaquette
