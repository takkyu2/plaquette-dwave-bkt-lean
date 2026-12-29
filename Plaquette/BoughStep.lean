module

public import Plaquette.BoughPatch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Comparison of first derivatives between scales whose side lengths differ at most by a factor two. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Bough
open Filter Topology Metric Coarse.Sky Arbor
open scoped Classical
variable {n m k d : ℕ} {a b t R V M L q x y z : ℝ} {f g : ℝ → ℝ} {F G : ℂ → ℂ}

variable {r p A : ℝ}

theorem Sample.step (h : Sample r M q f) (hm : 0 ≤ M)
    (hx : 0 < x) (hs : x^2 < R/2) (hr : R*x ≤ r) :
    |f (x^3)-f 0-x^3*q| ≤ 32*M/R^2*x^4 := by
  have hp : 0 < R := by linarith [sq_nonneg x]
  have hh : x^3 < r/2 := by linarith [mul_lt_mul_of_pos_right hs hx]
  refine (h _ (pow_pos hx 3) hh).trans ?_
  refine (div_le_div_of_nonneg_left (by positivity) (pow_pos (mul_pos hp hx) 2)
    (pow_le_pow_left₀ (mul_pos hp hx).le hr 2)).trans_eq ?_
  field_simp

theorem derivatives (hf : Sample (R*speed n) M q f) (hg : Sample (R*speed m) M p g)
    (hr : 0 < R) (hm : 0 ≤ M) (hn : n ≤ m) (h₂ : m ≤ twiceBox n)
    (hs : speed n^2 < R*ratio/2)
    (h₀ : |f 0 - g 0| ≤ A*speed n^4)
    (h₁ : |f (speed n^3) - g (speed n^3)| ≤ A*speed n^4) :
    |q-p| ≤ (2*A+64*M/(R*ratio)^2)*speed n := by
  have hp := speed_pos n
  have hv : R*ratio*speed n ≤ R*speed m := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (below h₂) hr.le
  have he := hf.step hm hp hs (hv.trans (mul_le_mul_of_nonneg_left (decreasing hn) hr.le))
  have hh := hg.step hm hp hs hv
  rw [abs_le] at he hh h₀ h₁ ⊢
  have hi : 64*M/(R*ratio)^2 = 2*(32*M/(R*ratio)^2) := by ring
  rw [hi]
  constructor <;> rw [← mul_le_mul_iff_right₀ (pow_pos hp 3)] <;> linarith

theorem small_speed (hr : 0 < R) :
    ∀ᶠ n in atTop, speed n^2 < R*ratio/2 := by
  have hh : Tendsto (fun n => speed n^2) atTop (𝓝 0) := by simpa using tends.pow 2
  exact hh.eventually (gt_mem_nhds (half_pos (mul_pos hr ratio_pos)))

end Bough
end Plaquette
