module

public import Plaquette.MolMix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! The trial state pays a uniformly bounded cost for the second longitudinal channel. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Crown
namespace Twins
open Matrix NormedSpace Tensor Filter Topology Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
variable {t w v u x y r n γ : ℝ}
  {J : Type} [Fintype J] [DecidableEq J] {i j : J}

variable {q : Mix} (J) [Nonempty J]
theorem Range.trial_bound (h : Range t q w r γ) :
    Gibbs.avg (trial J t r γ) (trial J t r γ - oven J t q γ) ≤ pop J*(t*w^2)+40 := by
  have k := gibbs_law (trial_sym J t r γ)
  have a := add_nonneg (k.square (liftDiff J)) (k.square (liftDiff J)ᵀ)
  have b : 0 ≤ t*(1-q.j)/8 := by nlinarith [q.pair.2,h.high]
  have c : 0 ≤ t*(q.v-q.w)/4 := by nlinarith [h.high,q.length.1,q.stagger.2]
  have d : t*(q.v-q.w)/4 ≤ 50 := by
    have e : q.v-q.w ≤ 1.25 := by linarith only [q.length.2,q.stagger.1]
    nlinarith [h.high,h.cap]
  have m : pop J * (t*(q.v-q.w)/4 * (2*((1/4-γ^2)/pop J))) =
      t*(q.v-q.w)/4 * (2*(1/4-γ^2)) := by
    have l := pop_pos J
    field_simp
  have z := h.toRingPoint.exchange_cost J (t*q.v)
  rw [oven,map_sub,map_add,h.toRingPoint.trial_cost J,z,map_smul,map_sub,
    map_smul,map_smul,map_add,diff_cost J h.toRingPoint]
  simp only [smul_eq_mul]
  rw [mul_sub (pop J),m]
  unfold square
  linarith only [mul_nonneg (pop_pos J).le (mul_nonneg b a),d,
    mul_nonneg c (sq_nonneg γ)]

theorem Range.lower (h : Range t q w r γ) :
    Real.exp (2*pop J*gain t w - 40) ≤ (exp (oven J t q γ)).trace := by
  have v := Gibbs.endpoint (trial_sym ..) (oven_sym ..) (h.trial_bound J)
  rw [h.toRingPoint.bill J,mul_comm (Real.exp (pop J * (t*w^2)+40)),
    ←div_le_iff₀ (Real.exp_pos _),←Real.exp_sub,show 2*pop J*Real.log (mass (t*w)) -
      (pop J*(t*w^2)+40) = 2*pop J*gain t w-40 by rw [gain];ring] at v
  exact v

def measure (t : ℝ) (q : Mix) (γ : ℝ) := Gibbs.avg (oven J t q γ)

omit [Nonempty J] in
theorem legal (t : ℝ) (q : Mix) (γ : ℝ) : Law (measure J t q γ) :=
  gibbs_law (oven_sym ..)

theorem Range.limit (h : Range t q w r γ) :
    measure J t q γ (drift J t q w γ) ≤ excess (pop J) 728 / pop J := by
  let X := oven J t q γ
  have hv : Gibbs.avg X (X - roof J t w) = -(pop J * Gibbs.avg X (drift J t q w γ)) := by
    unfold X
    rw [←neg_sub,roof_diff,map_neg,map_smul,smul_eq_mul]
  have hh := Gibbs.endpoint (oven_sym ..) (roof_sym ..) hv.le
  have hu := (h.lower J).trans (hh.trans
    (mul_le_mul_of_nonneg_left (roof_bound J h.toSaddle) (Real.exp_pos _).le))
  rw [←Real.exp_add,Real.exp_le_exp] at hu
  rw [measure,le_div_iff₀ (pop_pos J)]
  dsimp only [X,excess] at hu ⊢
  linarith only [hu,h.cap]

end Twins
end Crown
end Plaquette
