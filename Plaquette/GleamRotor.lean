module

public import Plaquette.GleamCurvature
public import Plaquette.FluxLaw
public import Plaquette.LinkGauge
public import Plaquette.Phasor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module

/-! The exact real trace of a uniformly distributed electronic twist. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Gleam
open Matrix Tensor Mirror NormedSpace Filter Topology
open scoped Matrix.Norms.Operator
set_option synthInstance.maxSize 4096
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {g β a t C : ℝ} {K J : Sq ι}

def pair (J : Sq ι) (a t : ℝ) :=
  phase a t • liftR J + phase (-a) t • liftR Jᵀ

def total (K J : Sq ι) := K + (J + Jᵀ)
def circular (K J : Sq ι) (a β t : ℝ) :=
  (exp (β • (liftR K + pair J a t))).trace
def doubled (K J : Sq ι) (a β t : ℝ) :=
  β • (dbl (liftR K) + Flux.rotor J a t)

omit [Fintype ι] [DecidableEq ι] [Nonempty ι] in
theorem at_zero (J : Sq ι) (a : ℝ) : pair J a 0 = liftR (J + Jᵀ) := by
  simp [pair,phase,liftR_add]

omit [Fintype ι] [DecidableEq ι] [Nonempty ι] in
theorem turn_real (J : Sq ι) (a t : ℝ) : dbl (pair J a t) = Flux.rotor J a t := by
  rw [← Flux.physical_bias,Flux.bias,pair,dbl_add]
  have hp : phase a t = Complex.exp (Flux.angle a t) := by
    rw [phase,Flux.angle,mul_comm a t,Complex.ofReal_mul]
  have hn : phase (-a) t = Complex.exp (-Flux.angle a t) := by
    rw [phase,Flux.angle,neg_mul,mul_comm a t,Complex.ofReal_neg,Complex.ofReal_mul,neg_mul]
  rw [hp,hn]; rfl

omit [Fintype ι] [DecidableEq ι] [Nonempty ι] in
theorem scale (u : ℝ) (X : CM ι) : dbl (u • X) = u • dbl X := by
  ext ⟨i,b⟩ ⟨j,c⟩
  cases b <;> cases c <;> simp [dbl,Complex.real_smul]

omit [Fintype ι] [DecidableEq ι] [Nonempty ι] in
theorem initial (K J : Sq ι) (a β : ℝ) : doubled K J a β 0 = dbl (liftR (β • total K J)) := by
  rw [doubled,← turn_real,at_zero,← dbl_add,← liftR_add,dbl_real]; rfl

omit [Fintype ι] [DecidableEq ι] [Nonempty ι] in
theorem symmetric (hh : K.IsSymm) (J : Sq ι) (a β t : ℝ) : (doubled K J a β t).IsSymm :=
  ((dbl_symm hh).add (Flux.rotor_symmetric J a t)).smul β

omit [Nonempty ι] in
theorem twice (K J : Sq ι) (a β t : ℝ) :
    (exp (doubled K J a β t)).trace = 2 * (circular K J a β t).re := by
  rw [doubled,← turn_real,← dbl_add,← scale,← dbl_exp,dbl_trace,circular]

theorem positive (hh : K.IsSymm) (J : Sq ι) (a β t : ℝ) :
    0 < (circular K J a β t).re := by
  linarith only [exp_trace_pos (symmetric hh J a β t),twice K J a β t]

omit [Nonempty ι] in
theorem avg_double (K X : Sq ι) :
    Gibbs.avg (dbl (liftR K)) (dbl (liftR X)) = Gibbs.avg K X := by
  simp only [Gibbs.avg,LinearMap.coe_mk,AddHom.coe_mk,← dbl_exp,← dbl_mul,dbl_trace,
    ← liftR_exp,← liftR_mul,liftR_trace,Complex.ofReal_re]
  rw [mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]

end Gleam
end Plaquette
