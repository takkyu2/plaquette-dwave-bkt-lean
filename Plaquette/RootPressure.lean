module

public import Plaquette.RootVar
public import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Uniform Lipschitz and strict convexity estimates, normalized per fermionic mode. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Charge
open Matrix NormedSpace Filter Topology
open scoped Matrix.Norms.L2Operator ComplexConjugate
variable {ι : Type} [Fintype ι] [DecidableEq ι] {Y : ℝ → CM (Fock ι)} {b x y B : ℝ}

def perMode (Y : ℝ → CM (Fock ι)) (x : ℝ) := Real.log (massT (Y x)) / count ι
def perSlope (Y : ℝ → CM (Fock ι)) (b x : ℝ) := b*mean (Y x) / count ι

theorem Tilt.slope (h : Tilt Y b) (x : ℝ) :
    HasDerivAt (perMode Y) (perSlope Y b x) x :=
  (h.logarithm x).div_const _

theorem Tilt.upper (h : Tilt Y b) (hN : 0 < count ι) (hb : 0 < b) (x : ℝ) :
    0 ≤ perSlope Y b x ∧ perSlope Y b x ≤ b := by
  obtain ⟨hl,hu⟩ := mean_range (h.1 x)
  exact ⟨div_nonneg (mul_nonneg hb.le hl) hN.le,
    (div_le_iff₀ hN).mpr (mul_le_mul_of_nonneg_left hu hb.le)⟩

theorem Tilt.secant (h : Tilt Y b) (hN : 0 < count ι) (hb : 0 < b) (hxy : x < y) :
    |perMode Y y - perMode Y x| ≤ b*|y-x| := by
  have hc : Continuous (perMode Y) := continuous_iff_continuousAt.mpr fun z =>
    (h.slope z).continuousAt
  obtain ⟨z,_,he⟩ := exists_hasDerivAt_eq_slope _ _ hxy hc.continuousOn (fun z _ => h.slope z)
  have hp := sub_pos.mpr hxy
  rw [← (eq_div_iff hp.ne').mp he,abs_mul,abs_of_nonneg (h.upper hN hb z).1]
  exact mul_le_mul_of_nonneg_right (h.upper hN hb z).2 (abs_nonneg _)

theorem Tilt.lip (h : Tilt Y b) (hN : 0 < count ι) (hb : 0 < b) (x y : ℝ) :
    |perMode Y x - perMode Y y| ≤ b*|x-y| := by
  rcases lt_trichotomy x y with hh|rfl|hh
  · rw [abs_sub_comm,abs_sub_comm x]
    exact h.secant hN hb hh
  · simp
  exact h.secant hN hb hh

theorem Tilt.bend (h : Tilt Y b) (hN : 0 < count ι) {u v : ℝ}
    (hv : ∀ x ∈ Set.Icc u v, B*count ι ≤ b^2*var (Y x)) :
    ConvexOn ℝ (Set.Icc u v) (fun x => perMode Y x - B/2*x^2) := by
  have hd (x : ℝ) : HasDerivAt (fun y => perMode Y y - B/2*y^2) (perSlope Y b x - B*x) x := by
    convert (h.slope x).sub (((hasDerivAt_id' x).pow 2).const_mul (B/2)) using 1
    ring
  have he (x : ℝ) : HasDerivAt (fun y => perSlope Y b y - B*y) (b^2*var (Y x)/count ι-B) x := by
    convert (((h.respond x).const_mul b).div_const (count ι)).sub
      ((hasDerivAt_id' x).const_mul B) using 1
    · funext y; simp [perSlope,div_eq_mul_inv]
    ring
  refine convexOn_of_deriv2_nonneg' (convex_Icc ..)
    (fun x _ => (hd x).differentiableAt.differentiableWithinAt) ?_ ?_
  · rw [funext (fun x => (hd x).deriv)]
    exact fun x _ => (he x).differentiableAt.differentiableWithinAt
  intro x hx
  rw [Function.iterate_succ_apply',Function.iterate_one,funext (fun x => (hd x).deriv),
    (he x).deriv,sub_nonneg,le_div_iff₀ hN]
  exact hv x hx

end Charge
end Plaquette
