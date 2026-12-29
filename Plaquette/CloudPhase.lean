module

public import Plaquette.CloudTaylor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Positive real part on the central arc without a thermodynamic variance limit. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Cloud
open Filter Topology Metric Coarse.Sky
variable {F f g p : ℂ → ℂ} {x y z : ℂ} {R M A B S t : ℝ} {k n : ℕ}

def angle (t : ℝ) : ℂ := t*Complex.I
def spin (k : ℕ) (t : ℝ) := Complex.exp (-(k:ℂ)*angle t)
def wave (F : ℂ → ℂ) (k : ℕ) (t : ℝ) := spin k t * F (angle t)

@[simp] theorem angle_norm (t : ℝ) : ‖angle t‖ = |t| := by simp [angle]
@[simp] theorem spin_norm (k : ℕ) (t : ℝ) : ‖spin k t‖ = 1 := by simp [spin,angle,Complex.norm_exp]
@[simp] theorem wave_norm (F : ℂ → ℂ) (k : ℕ) (t : ℝ) :
    ‖wave F k t‖ = ‖F (angle t)‖ := by simp [wave]

theorem Input.angle_form (h : Input R M k F) (ht : |t| < R/2) :
    ∃ a : ℝ, ∃ w : ℂ, |a| ≤ 32*M/R^2 ∧ ‖w‖ ≤ 128*M/R^3*|t|^3 ∧
      wave F k t = ↑(Real.exp (-a*t^2) * (F 0).re) * Complex.exp w := by
  obtain ⟨f,hf⟩ := h.log
  have hz : angle t ∈ disk (R/2) := mem_ball_zero_iff.mpr (by rwa [angle_norm])
  obtain ⟨a,b,ha,hb,he⟩ := taylor hf h.radius h.cost hz
  refine ⟨a,b*(angle t)^3,ha,by rw [norm_mul,norm_pow,angle_norm];gcongr,?_⟩
  have hv := hf.equals _ (ball_subset_ball (by linarith [h.radius] : R/2 ≤ R) hz)
  have h₀ : F 0 ≠ 0 := h.safe _ (mem_ball_self h.radius)
  have h₁ : ((F 0).re:ℂ) = F 0 := Complex.ext rfl h.phase.symm
  have hs : (angle t)^2 = -((t:ℂ)^2) := by rw [angle,mul_pow,Complex.I_sq,mul_neg_one]
  rw [wave,spin,← (eq_div_iff h₀).mp hv,← mul_assoc,← Complex.exp_add,he,hs,
    Complex.ofReal_mul,h₁,Complex.ofReal_exp,mul_right_comm _ (F 0),← Complex.exp_add]
  push_cast
  ring_nf

theorem near (hx : ‖x‖ ≤ 1/8) :
    ‖Complex.exp x‖ ≤ 2*(Complex.exp x).re ∧ 1/2 ≤ (Complex.exp x).re := by
  have h := Complex.norm_exp_sub_one_le (by linarith : ‖x‖ ≤ 1)
  have he := (Complex.abs_re_le_norm _).trans h
  rw [Complex.sub_re,Complex.one_re,abs_le] at he
  have hn := norm_sub_norm_le (Complex.exp x) 1
  rw [norm_one] at hn
  constructor <;> linarith

end Cloud
end Plaquette
