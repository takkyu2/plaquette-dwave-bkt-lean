module

public import Plaquette.ITilt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Two signs of a fourth-order remainder. On the half-circle of negative cosine the exponential does not exceed one. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Circle
open Harmonic Filter Topology
variable {x y s t r a b d K : ℝ} {i j k : ℤ} {n N : ℕ}

variable {F : ℂ → ℂ} {u : ℤ → ℝ}

theorem ratio_le (hx : 0 ≤ x) (j : ℤ) : ratio x j ≤ 1 := by
  rw [ratio,div_le_iff₀ (center_pos hx),one_mul]
  simpa using tilted hx 0 j

def average (u : ℤ → ℝ) (j : ℤ) := (u (j-1) + u (j+1))/2

theorem Four.cos (h : Four F u) :
    Four (fun z => wave z * F z) (average u) := by
  intro z
  have he := (((h.shift 1).add (h.shift (-1))).mul (1/2)) z
  have hh : wave z * F z = (↑((1:ℝ)/2):ℂ) *
      (Complex.exp (z * ↑(1:ℤ)) * F z + Complex.exp (z * ↑(-1:ℤ)) * F z) := by
    simp [wave];ring
  dsimp only
  rw [hh]
  refine he.congr_fun fun j => ?_
  simp [average]
  ring

theorem bounded_real {M l z : ℝ} (hl : l ≤ z) (hm : z ≤ M) :
    ‖(z:ℂ) - M‖ ≤ M-l := by
  rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr hm)]
  linarith

def bend (x : ℝ) (j : ℤ) := I x j - 2 * average (I x) j + average (average (I x)) j

theorem bend_four (x : ℝ) :
    Four (fun z => (1-wave z)^2 * lamp x z) (bend x) := by
  have h := lamp_four x
  intro z
  have he := ((h.sub (h.cos.mul 2)).add h.cos.cos) z
  convert he using 1
  · rfl
  dsimp only
  push_cast
  ring

theorem bend_real (x t : ℝ) :
    (1-wave (t*Complex.I))^2 * lamp x (t*Complex.I) =
      (↑((1-Real.cos t)^2 * Real.exp (x*Real.cos t):ℝ):ℂ) := by
  rw [wave_real,lamp_real];push_cast;rfl

theorem small_bend (hx : 0 ≤ x) (t : ℝ) :
    (1-Real.cos t)^2 * Real.exp (x*Real.cos t) ≤ 4 * Real.exp x := by
  exact mul_le_mul (by nlinarith [Real.neg_one_le_cos t,Real.cos_le_one t])
    (Real.exp_le_exp.mpr (mul_le_of_le_one_right hx (Real.cos_le_one t))) (by positivity)
    (by norm_num)

theorem bend_positive (hx : 0 ≤ x) : 0 ≤ bend x 0 := by
  refine (bend_four x).positive (M:=4*Real.exp x) fun t => ?_
  rw [bend_real];exact bounded_real (by positivity) (small_bend hx t)

theorem bend_lower (hx : 0 ≤ x) : -4 ≤ average (bend x) 0 := by
  refine (bend_four x).cos.positive (M:=4*Real.exp x) fun t => ?_
  rw [bend_real,wave_real,← Complex.ofReal_mul]
  refine bounded_real ?_ ((mul_le_of_le_one_left (by positivity) (Real.cos_le_one t)).trans
    (small_bend hx t))
  rcases le_total 0 (Real.cos t) with hc|hc
  · exact (by norm_num : (-4:ℝ) ≤ 0).trans (by positivity)
  have hh : (1-Real.cos t)^2 * Real.exp (x*Real.cos t) ≤ 4 * 1 :=
    mul_le_mul (by nlinarith [Real.neg_one_le_cos t])
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hx hc)) (by positivity) (by norm_num)
  linarith only [hh,mul_le_mul_of_nonneg_right (Real.neg_one_le_cos t)
    (by positivity : 0 ≤ (1-Real.cos t)^2 * Real.exp (x*Real.cos t))]

end Circle
end Plaquette
