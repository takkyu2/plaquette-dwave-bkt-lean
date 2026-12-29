module

public import Plaquette.AirBox
public import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Barriers on the two half disks for extending small real bounds. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Air
open Filter Topology Metric Coarse.Sky
variable {R r B A M L : ℝ} {F G : ℂ → ℂ} {f g : ℝ → ℂ} {x y z : ℂ}
    {u v : ℕ → ℂ → ℂ} {p q : ℕ → ℝ → ℂ}

variable {s a b c d : ℝ} {k : ℕ}

def hull (r s : ℝ) := closedBall (0:ℂ) r ∩ {z | 0 ≤ s*z.im}
def barrier (r s c : ℝ) (z : ℂ) :=
  Complex.exp ((c:ℂ)*(z^2-(2:ℂ)*r*s*Complex.I*z))

theorem barrier_holo (r s c : ℝ) : Differentiable ℂ (barrier r s c) := by
  unfold barrier;fun_prop

theorem barrier_norm (r s c : ℝ) (z : ℂ) :
    ‖barrier r s c z‖ = Real.exp (c * (z.re^2 - z.im^2 + 2*r*(s*z.im))) := by
  rw [barrier,Complex.norm_exp]
  congr 1
  simp [pow_two,Complex.mul_re,Complex.mul_im]
  ring_nf
  simp

theorem barrier_diam (hc : 0 ≤ c) (hz : z.im = 0) : 1 ≤ ‖barrier r s c z‖ := by
  rw [barrier_norm,hz]
  simp only [mul_zero,add_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,sub_zero]
  exact Real.one_le_exp (by positivity)

theorem barrier_arc (hc : 0 ≤ c) (hs : |s| = 1) (hz : ‖z‖ = r) (hi : 0 ≤ s*z.im) :
    Real.exp (c*r^2) ≤ ‖barrier r s c z‖ := by
  have hu : s*z.im ≤ r := by
    rw [← hz]
    exact (le_abs_self _).trans (by rw [abs_mul,hs,one_mul];exact Complex.abs_im_le_norm _)
  have ht : r^2 = z.re*z.re + z.im*z.im := by
    rw [← hz,Complex.sq_norm,Complex.normSq_apply]
  have he : (s*z.im)^2 = z.im^2 := by rw [mul_pow,← sq_abs s,hs,one_pow,one_mul]
  rw [barrier_norm]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by
    nlinarith only [ht,he,mul_le_mul_of_nonneg_right hu hi]) hc)

theorem hull_closed (r s : ℝ) : IsClosed (hull r s) :=
  isClosed_closedBall.inter (isClosed_le continuous_const (continuous_const.mul Complex.continuous_im))

theorem edge (hz : z ∈ frontier (hull r s)) (hs : |s| = 1) :
    z ∈ hull r s ∧ (z.im = 0 ∨ ‖z‖ = r) := by
  have hm : z ∈ hull r s := (hull_closed ..).closure_eq ▸ hz.1
  refine ⟨hm,?_⟩
  by_contra! hn
  have ht : ‖z‖ < r := lt_of_le_of_ne (by simpa [Metric.mem_closedBall] using hm.1) hn.2
  have hh : 0 < s*z.im := lt_of_le_of_ne hm.2
    (mul_ne_zero (abs_pos.mp (by linarith)) hn.1).symm
  apply hz.2
  apply mem_interior_iff_mem_nhds.mpr
  have hmem : z ∈ Metric.ball (0:ℂ) r := by simpa [mem_ball]
  exact inter_mem (mem_of_superset (isOpen_ball.mem_nhds hmem) ball_subset_closedBall)
    (mem_of_superset ((isOpen_lt continuous_const
      (continuous_const.mul Complex.continuous_im)).mem_nhds hh) (fun _ h => le_of_lt h))

end Air
end Plaquette
