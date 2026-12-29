module

public import Plaquette.GleamRotor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module

/-! Analyticity of the directed hopping trace and the real-angle second difference. -/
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

def entire (K J : Sq ι) (a β : ℝ) (z : ℂ) :=
  (exp ((β:ℂ) • (liftR K + (Complex.exp (↑a*z*Complex.I) • liftR J +
     Complex.exp (↑(-a)*z*Complex.I) • liftR Jᵀ)))).trace

omit [Nonempty ι] in
theorem analytic (K J : Sq ι) (a β : ℝ) : Differentiable ℂ (entire K J a β) := by
  have he : Differentiable ℂ (exp : CM ι → CM ι) :=
    fun M => (exp_analytic (𝕂:=ℂ) M).differentiableAt
  have hG : Differentiable ℂ (fun z : ℂ => (β:ℂ) • (liftR K +
      (Complex.exp (↑a*z*Complex.I) • liftR J + Complex.exp (↑(-a)*z*Complex.I) • liftR Jᵀ))) := by
    fun_prop
  exact (traceLinearMap ι ℂ ℂ).toContinuousLinearMap.differentiable.comp (he.comp hG)

omit [Nonempty ι] in
theorem restriction (K J : Sq ι) (a β t : ℝ) : entire K J a β t = circular K J a β t := by
  simp only [entire,circular,pair,phase,Complex.ofReal_mul,Complex.coe_smul]

theorem smooth (hh : K.IsSymm) (J : Sq ι) (a β : ℝ) :
    Differentiable ℝ (equilibrium β (circular K J a β)) := by
  intro t
  have hp := positive hh J a β t
  rw [← restriction] at hp
  change DifferentiableAt ℝ (fun x => -β⁻¹ * Real.log (circular K J a β x).re) t
  simp only [← restriction]
  exact (((analytic K J a β t).hasDerivAt.real_of_complex.log hp.ne').const_mul _).differentiableAt

omit [Fintype ι] [DecidableEq ι] [Nonempty ι] in
theorem difference (K J : Sq ι) (a β t : ℝ) :
    doubled K J a β 0 + doubled K J a β 0 -
      (doubled K J a β t + doubled K J a β (-t)) =
        (β * (2-2*Real.cos (t*a))) • dbl (liftR (J + Jᵀ)) := by
  have h := Flux.rotor_pair J a 0 t
  rw [zero_add,zero_sub] at h
  have hj : dbl (liftR (J + Jᵀ)) = Flux.rotor J a 0 := by rw [← turn_real,at_zero]
  simp only [doubled,hj,← smul_add]
  rw [add_add_add_comm (dbl _) (Flux.rotor J a t),h]
  module

end Gleam
end Plaquette
