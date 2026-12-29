module

public import Plaquette.CrownBalance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Insert the true interacting Gibbs law into the upper comparison. The mean of the sum of all normalized squares is logarithmic over the group size. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Crown
open Filter Topology
variable {t w v u x y r q n γ : ℝ}

open Matrix NormedSpace Tensor
open scoped Matrix.Norms.L2Operator
variable {κ : Type} [Fintype κ] [DecidableEq κ]
  {A C R S Z P Q X Y : Sq κ} {f : Sq κ →ₗ[ℝ] ℝ}

variable {J : Type} [Fintype J] [DecidableEq J] {i j : J}

variable (J) [Nonempty J]

def excess (m t : ℝ) := 4*Real.log (m+1) + 2*(t+1)

theorem roof_bound (h : Saddle t w) :
    (exp (roof J t w)).trace ≤ Real.exp (2*pop J*gain t w + excess (pop J) t) := by
  rw [roof,twin_trace]
  have hp := pop_pos J
  have hh : (exp (zone (pop J) t w (lengthSq J))).trace ≤ (pop J+1)^2 *
      Real.exp (pop J*gain t w + (t+1)) := radial_upper J h
  refine (pow_le_pow_left₀ (exp_trace_pos (zone_sym J t w)).le hh 2).trans_eq ?_
  rw [show 2*pop J*gain t w + excess (pop J) t =
      (2:ℕ) * ((2:ℕ)*Real.log (pop J+1) + (pop J*gain t w + (t+1))) by
    unfold excess;push_cast;ring,Real.exp_nat_mul,Real.exp_add (↑(2:ℕ)*Real.log (pop J+1)),Real.exp_nat_mul,Real.exp_log (by positivity)]

theorem RingPoint.concentrate (h : RingPoint t w r γ) (q : ℝ) :
    Gibbs.avg (engine J t q γ) (losses J t q w γ) ≤ excess (pop J) t / pop J := by
  let X := engine J t q γ
  have hv : Gibbs.avg X (X - roof J t w) = -(pop J * Gibbs.avg X (losses J t q w γ)) := by
    unfold X
    rw [← neg_sub,balance,map_neg,map_smul,smul_eq_mul]
  have hh := Gibbs.endpoint (engine_sym ..) (roof_sym ..) hv.le
  have hu := (h.lower J q).trans (hh.trans
    (mul_le_mul_of_nonneg_left (roof_bound J h.toSaddle) (Real.exp_pos _).le))
  rw [← Real.exp_add,Real.exp_le_exp] at hu
  rw [le_div_iff₀ (pop_pos J)]
  dsimp only [X] at hu
  linarith

omit [DecidableEq J] in
theorem rates_nn (h : Saddle t w) : 0 ≤ excess (pop J) t := by
  have hh := Real.log_nonneg (show 1 ≤ pop J + 1 by linarith [pop_pos J])
  unfold excess; linarith [h.high]

omit [DecidableEq J] [Nonempty J] in
theorem excess_mono {d : ℝ} (ht : t ≤ d) : excess (pop J) t ≤ excess (pop J) d :=
  by unfold excess;linarith

end Crown
end Plaquette
