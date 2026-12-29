module

public import Plaquette.PoissonField
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp

/-! Poisson summation in one pair-current sector. The upper bound before removing the external energy is independent of the perturbation. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Height
open Tensor

variable {n : ℕ}

open Harmonic
variable {K : ℝ}

def planeGas (K : ℝ) (f : Flow n) (u : Face n) (A : Flow n) (m : NeutralZ n) :=
  Complex.exp ((↑(edge A f/K-cost (free A)/(2*K):ℝ)):ℂ) *
    vortex K (u-lift A) m

def envelope (K : ℝ) (m : NeutralZ n) :=
  Real.exp (-2*Real.pi^2*K*Jacobi.q (inverseL n) (chargeZ m))

theorem vortex_norm (K : ℝ) (u : Face n) (m : NeutralZ n) :
    ‖vortex K u m‖ = envelope K m := by
  rw [vortex,Complex.norm_exp,envelope,Complex.sub_re,Complex.ofReal_re,Complex.mul_I_re,
    Complex.ofReal_im,neg_zero,sub_zero]

theorem envelope_sum (hk : 0 < K) (n : ℕ) : Summable (envelope (n:=n) K) :=
  (vortex_sum hk (0:Face n)).norm.congr (fun m => vortex_norm _ _ m)

theorem weight_norm (K : ℝ) (J : Flow n) : ‖realWeight K J‖ = Real.exp (-cost J/(2*K)) := by
  rw [realWeight,Complex.norm_exp,Complex.ofReal_re]

theorem weight_le (hk : 0 < K) (J : Flow n) : ‖realWeight K J‖ ≤ 1 := by
  rw [weight_norm,Real.exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (edge_nonneg J)) (by positivity)

theorem planeGas_sum (hk : 0 < K) (f : Flow n) (u : Face n) (A : Flow n) :
    Summable (planeGas K f u A) :=
  (vortex_sum hk _).mul_left _

theorem planeGas_le (hk : 0 < K) (f : Flow n) (u : Face n) (A : Flow n) (m : NeutralZ n) :
    ‖planeGas K f u A m‖ ≤ Real.exp (edge A f/K)*envelope K m := by
  rw [planeGas,norm_mul,vortex_norm,Complex.norm_exp,Complex.ofReal_re]
  exact mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (sub_le_self _ (div_nonneg (edge_nonneg _) (by positivity))))
      (Real.exp_pos _).le

theorem planeGas_join (K : ℝ) (I A : Flow n) (m : NeutralZ n) :
    realWeight K (free I)*planeGas K (free I) (lift I) A m =
      realWeight K (free (I-A))*vortex K (lift (I-A)) m := by
  rw [planeGas,← mul_assoc,realWeight,realWeight,← Complex.exp_add,← Complex.ofReal_add,
    free_sub,shift_cost,free_projection,lift_sub]
  congr 3
  ring

theorem uniform_planeGas (hk : 0 < K) (I A : Flow n) (m : NeutralZ n) :
    ‖realWeight K (free I) * planeGas K (free I) (lift I) A m‖ ≤ envelope K m := by
  rw [planeGas_join,norm_mul,vortex_norm]
  exact mul_le_of_le_one_left (Real.exp_pos _).le (weight_le hk _)

def sectorPrice (K : ℝ) (A : Flow n) (j : Current n) := realWeight K (realJ j - A)

theorem gaussian_sector (n : ℕ) (hk : 0 < K) :
    ∃ c : ℝ, 0 < c ∧ ∀ (x y : Site n) (w : Winding) (A : Flow n),
      (∑' j : Sector x y w, sectorPrice K A j.val) =
      (c:ℂ) * realWeight K (field x y w) *
        ∑' m, planeGas K (field x y w) (offset x y w) A m := by
  obtain ⟨c,hc,h⟩ := poisson_field n hk
  refine ⟨c,hc,fun x y w A => ?_⟩
  rw [sector_tsum]
  have he (k : Pinned n) : sectorPrice K A (wire x y w+cycleJ k) =
      rough K (realJ (wire x y w)-A) k := by
    rw [sectorPrice,realJ_add,cycle_act,rough,add_sub_right_comm]
  simp_rw [he]
  rw [h,mul_assoc,mul_assoc]
  congr 1
  rw [← tsum_mul_left,← tsum_mul_left]
  exact tsum_congr fun m => (planeGas_join K (realJ (wire x y w)) A m).symm

end Height
end Plaquette
