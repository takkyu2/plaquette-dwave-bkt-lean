module

public import Plaquette.LaceUniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! Factorization of the full two-angle cosine transform with no directional restriction. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace SpinWave
open Filter Topology PairLimit Height
set_option synthInstance.maxSize 4096

open Harmonic Flux
variable {K L β r s t u ε a : ℝ}

open Horizon
variable {n : ℕ} {f : Winding → ℝ}
  {P I E : Type} [Fintype P] [DecidableEq P] [Fintype I] [Fintype E]
  {G : Cell P I E} {k : Option ℕ}


def jointWave (t u : ℝ) (w : Winding) :=
  Real.cos (((w false:ℝ)/2)*t + ((w true:ℝ)/2)*u)

theorem joint_unit (t u : ℝ) : UnitTest (jointWave t u) := fun _ => Real.abs_cos_le_one _

def sinePart (K t : ℝ) (j : ℤ) := Real.sin ((j:ℝ)*t) * single K j

theorem sine_zero (hK : 0 < K) (t : ℝ) : HasSum (sinePart K t) 0 := by
  have h : Summable (sinePart K t) :=
    Summable.of_norm_bounded (single_sum hK) fun j => by
      rw [Real.norm_eq_abs,sinePart,abs_mul,abs_of_pos (single_pos _ _)]
      exact mul_le_of_le_one_left (single_pos _ _).le (Real.abs_sin_le_one _)
  have he : HasSum (sinePart K t) (-(∑' j, sinePart K t j)) := by
    apply ((Equiv.neg ℤ).hasSum_iff.mpr h.hasSum.neg).congr_fun
    intro j
    simp [sinePart,single,neg_mul]
  have hz := h.hasSum.unique he
  exact (show (∑' j, sinePart K t j) = 0 by linarith) ▸ h.hasSum

theorem joint_mean (hK : 0 < K) (t u : ℝ) :
    mean K (jointWave t u) = curve K t * curve K u := by
  have hc := (angular_sum hK t).hasSum.mul (angular_sum hK u).hasSum
    (summable_mul_of_summable_norm (angular_sum hK t).norm (angular_sum hK u).norm)
  have hs := (sine_zero hK t).mul (sine_zero hK u)
    (summable_mul_of_summable_norm (sine_zero hK t).summable.norm (sine_zero hK u).summable.norm)
  have hz := (view false).hasSum_iff.mpr (hc.sub hs)
  rw [zero_mul,sub_zero] at hz
  have hw : HasSum (fun w => jointWave t u (twice w) * shape K w)
      ((∑' j, modulated K t j)*(∑' j, modulated K u j)) := by
    refine hz.congr_fun fun w => ?_
    simp [view,modulated,sinePart,jointWave,twice,shape,Real.cos_add]
    ring
  rw [mean,hw.tsum_eq,curve,curve,div_mul_div_comm,pow_two]
  rfl

end SpinWave
end Plaquette
