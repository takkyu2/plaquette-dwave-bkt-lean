module

public import Plaquette.PolarRoot
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The radial loss has a quantitative quadratic bound up to both endpoints. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Crown
open Filter Topology
variable {t w v u x y r q n γ : ℝ}

theorem deriv_gain (t u : ℝ) : HasDerivAt (gain t) (t*(orient t u-u)) u := by
  have hg : gain t = fun x => -(t*x)/2 + Real.log (1 + Real.exp (t*x)) - t/2*x^2 := by
    ext; rw [gain,log_mass]
  rw [hg]
  have ht := (hasDerivAt_id' u).const_mul t
  have hl := (((Real.hasDerivAt_exp (t*u)).comp u ht).const_add 1).log (by change 1+Real.exp (t*u) ≠ 0;positivity)
  convert ((ht.neg.div_const 2).add hl).sub (((hasDerivAt_id' u).pow 2).const_mul (t/2)) using 1
  · ext; simp
  norm_num [orient,Function.comp_apply]
  field_simp
  ring

theorem deriv_peak (t w u : ℝ) :
    HasDerivAt (fun x => gain t x + (x-w)^2) (t*(orient t u-u)+2*(u-w)) u := by
  convert (deriv_gain t u).add (((hasDerivAt_id' u).sub_const w).pow 2) using 1
  norm_num

theorem Saddle.peak (h : Saddle t w) (hu : 1/4 ≤ u) : gain t u + (u-w)^2 ≤ gain t w := by
  let g := fun x => gain t x + (x-w)^2
  have hw : w ∈ Set.Ici (1/4:ℝ) := by rw [Set.mem_Ici];linarith [h.left]
  have ht := h.high
  have hz : g w = gain t w := by simp [g]
  refine le_trans ?_ hz.le
  rcases le_total u w with hi|hi
  · have hm : MonotoneOn g (Set.Icc u w) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
        (fun x _ => (deriv_peak t w x).continuousAt.continuousWithinAt)
        (fun x _ => (deriv_peak t w x).hasDerivWithinAt) ?_
      intro x hx
      have hh : u ≤ x ∧ x ≤ w := interior_subset hx
      have he := contraction ht (show x ∈ Set.Ici (1/4:ℝ) from hu.trans hh.1) hw hh.2
      simp only [h.fixed] at he
      linarith only [mul_le_mul_of_nonneg_left he (by linarith : 0 ≤ t),
        mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr hh.2),hh.2]
    exact hm (Set.left_mem_Icc.mpr hi) (Set.right_mem_Icc.mpr hi) hi
  have hm : AntitoneOn g (Set.Icc w u) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (fun x _ => (deriv_peak t w x).continuousAt.continuousWithinAt)
      (fun x _ => (deriv_peak t w x).hasDerivWithinAt) ?_
    intro x hx
    have hh : w ≤ x ∧ x ≤ u := interior_subset hx
    have he := contraction ht hw (show x ∈ Set.Ici (1/4:ℝ) from le_trans hw hh.1) hh.1
    simp only [h.fixed] at he
    linarith only [mul_le_mul_of_nonneg_left he (by linarith : 0 ≤ t),
      mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr hh.1),hh.1]
  exact hm (Set.left_mem_Icc.mpr hi) (Set.right_mem_Icc.mpr hi) hi

theorem gain_even (t u : ℝ) : gain t (-u) = gain t u := by
  unfold gain mass
  rw [mul_neg,neg_neg,neg_sq,add_comm (Real.exp _)]

theorem Saddle.floor (h : Saddle t w) : t/8 ≤ gain t w := by
  have hh : t*(1/2)/2 ≤ Real.log (mass (t*(1/2))) := by
    rw [← Real.exp_le_exp,Real.exp_log (mass_pos _),mass]
    exact le_add_of_nonneg_left (by positivity)
  have hp := h.peak (u:=1/2) (by norm_num)
  rw [gain] at hp
  linarith [sq_nonneg (1/2-w)]

end Crown
end Plaquette
