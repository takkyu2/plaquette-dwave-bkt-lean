module

public import Plaquette.TwinTrace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Two-parameter semiconvexity with independent real background twists in each direction. -/
@[expose] public section
noncomputable section
open Finset Filter Topology
namespace Plaquette
namespace Harmonic



open Matrix NormedSpace Flux
set_option synthInstance.maxSize 4096
variable {P I E : Type} [Fintype P] [DecidableEq P] [Fintype I] [Fintype E]
  (c : Cell P I E) (n : ℕ) (k : Option ℕ) (β : ℝ)

def bulb (t : AnglesR) (e : Bond n) := lamp c n k β e.2 (t e.2) e
def cabin (t : AnglesR) := dbl (liftR (localGen c k β n)) + ∑ e, bulb c n k β t e
def baseZ (t : AnglesR) := (exp (cabin c n k β t)).trace

theorem sym_cabin (t : AnglesR) : (cabin c n k β t).IsSymm :=
  (dbl_symm (localGen_symm c k β n)).add (symm_sum _ _ fun _ => rotor_symmetric _ _ _)

theorem baseZ_eq (hk : valid (Mode n P) k) (t : AnglesR) :
    baseZ c n k β t =
      2 * (twin c k β (1 : RealOp P n k) (traceField (inR t))).re := by
  rw [← spread_one c k β hk,baseZ,twin,linkTrace,liftR_one,mul_one,← dbl_trace,dbl_exp]
  suffices cabin c n k β t =
      dbl (gen (localGen c k β n) (edgeGen c k β) 1 (sweep (inR t))) by rw [this]
  simp only [gen,dbl_add,dbl_sum,Pi.one_apply,one_mul,cabin]
  exact congrArg _ (sum_congr rfl fun e _ =>
    (physical_bias (edgeGen c k β e) (weight e.2 e) (t e.2)).symm)

theorem baseZ_pos (hk : valid (Mode n P) k) (t : AnglesR) :
    0 < baseZ c n k β t := by
  let := sector_nonempty hk
  exact exp_trace_pos (sym_cabin c n k β t)

theorem baseZ_zero (hk : valid (Mode n P) k) :
    baseZ c n k β 0 = 2 * Z k (H c n) β := by
  rw [baseZ_eq c n k β hk,show traceField (inR 0) = (0 : LinkField n) by
    ext; simp [inR,traceField],twin,linkTrace_zero,physical_gen,mul_one,Complex.ofReal_re]; rfl

variable (a : Bool) (b : ℝ)

theorem line_bracket (t s : ℝ) :
    cabin c n k β (axisLine a b t) + cabin c n k β (axisLine a b t) -
      (cabin c n k β (axisLine a b (t+s)) + cabin c n k β (axisLine a b (t-s))) =
    ∑ e : Bond n, (2 - 2 * Real.cos (s*weight a e)) • lamp c n k β a t e := by
  rw [cabin,cabin,cabin,add_add_add_comm,
    add_add_add_comm (dbl (liftR (localGen c k β n))) _ (dbl (liftR (localGen c k β n))) _,
    add_sub_add_left_eq_sub,← sum_add_distrib,← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun e _ => ?_
  by_cases h : e.2 = a
  · simp only [bulb,axisLine,h,ite_true,lamp,rotor_pair,sub_smul,two_smul]
  · simp [bulb,axisLine,h,weight]

theorem line_curvature (hk : valid (Mode n P) k) (hβ : 0 ≤ β) :
    lowerCurvature (fun t => Real.log (baseZ c n k β (axisLine a b t))) (bare c β) := by
  let := sector_nonempty hk
  intro t s
  have hx := log_mid (sym_cabin c n k β (axisLine a b t))
    (sym_cabin c n k β (axisLine a b (t+s))) (sym_cabin c n k β (axisLine a b (t-s)))
  rw [line_bracket] at hx
  have hb := Gibbs.avg_le (sym_cabin c n k β (axisLine a b t)) (wire_bound c n k β a hβ t s
    (fun e => 2 - 2 * Real.cos (s*weight a e)) (fun e => cos_loss2 _))
  unfold baseZ
  exact le_trans (le_of_eq (by ring)) (hx.trans hb)

theorem line_period (hk : valid (Mode n P) k) (t : ℝ) :
    baseZ c n k β (axisLine a b (t+4*Real.pi)) = baseZ c n k β (axisLine a b t) := by
  rw [baseZ_eq c n k β hk,baseZ_eq c n k β hk]
  simp only [twin,linkTrace,gen,Complex.exp_neg,real_line]

theorem line_continuous (hk : valid (Mode n P) k) :
    Continuous (fun t => Real.log (baseZ c n k β (axisLine a b t))) := by
  apply Continuous.log _ (fun t => (baseZ_pos c n k β hk _).ne')
  simp_rw [baseZ_eq c n k β hk]
  refine continuous_const.mul (Complex.continuous_re.comp ?_)
  exact ((allTrace_holo (localGen c k β n) (edgeGen c k β)).continuous).comp
    (show Continuous (fun t => traceField (inR (axisLine a b t)) : ℝ → LinkField n) from
      continuous_pi fun e => by
        simp only [traceField,inR,axisLine,Pi.smul_apply]; split <;> fun_prop)

end Harmonic
end Plaquette
