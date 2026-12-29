module

public import Plaquette.IBessel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The two-step Bessel recurrence follows by exact coefficient differentiation, without assumptions on the tails. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Circle
open Harmonic Filter Topology
variable {x y s t r a b d K : ℝ} {i j k : ℤ} {n N : ℕ}

variable {F G : ℂ → ℂ} {u v : ℤ → ℝ}

theorem Four.flip (h : Four F u) :
    Wave (fun z => F (z * (Complex.I/2))) (fun k => ↑(u k)) := by
  intro z
  simpa only [tone,← mul_assoc] using h (z*(Complex.I/2))

theorem Four.grad (h : Four F u) (g : Four G v) (hd : ∀ z, HasDerivAt F (G z) z) (k : ℤ) :
    (k:ℝ) * u k = v k := by
  let c : ℂ := Complex.I/2
  have hh : Wave (deriv (fun z => F (z * (Complex.I/2)))) (fun j => c * (v j:ℂ)) := by
    intro z
    have h₁ := (hd (z*c)).comp z ((hasDerivAt_id' z).mul_const c)
    have he : deriv (fun z => F (z * (Complex.I/2))) z = c * G (z*c) := by
      rw [show (fun z => F (z * (Complex.I/2))) = F ∘ (fun z => z*c) by rfl,h₁.deriv,one_mul,mul_comm]
    rw [he]
    exact ((g.flip z).mul_left c).congr_fun fun j => by simp [mul_left_comm]
  have he := congrFun (h.flip.derivative.unique hh) k
  change c * (k:ℂ) * u k = c * v k at he
  rw [mul_assoc,mul_right_inj' (by unfold c; simp : c ≠ 0)] at he
  exact_mod_cast he

theorem recur (x : ℝ) (k : ℤ) :
    (k:ℝ) * I x k = x/2 * (I x (k-1) - I x (k+1)) := by
  have hh := lamp_four x
  have he := ((hh.shift 1).sub (hh.shift (-1))).mul (x/2)
  simp only [sub_neg_eq_add] at he
  refine hh.grad he ?_ k
  intro z
  have h := (((((hasDerivAt_id' z).cexp.add (hasDerivAt_id' z).neg.cexp).div_const 2).const_mul
    (x:ℂ))).cexp
  unfold lamp wave
  convert h using 1
  dsimp only [Pi.add_apply,Pi.neg_apply]
  push_cast
  ring_nf

theorem ratio_recur (x : ℝ) (k : ℤ) :
    x * (ratio x (k-1) - ratio x (k+1)) = 2 * k * ratio x k := by
  unfold ratio
  rw [← sub_div,← mul_div_assoc,← mul_div_assoc]
  exact congrArg (· / I x 0) (by linarith only [recur x k])

theorem ratio_symm (x : ℝ) (k : ℤ) : ratio x (-k) = ratio x k := by simp [ratio,symmetric]
theorem ratio_zero (hx : 0 ≤ x) : ratio x 0 = 1 := div_self (center_pos hx).ne'
theorem ratio_nonneg (hx : 0 ≤ x) (k : ℤ) : 0 ≤ ratio x k :=
  div_nonneg (nonneg hx k) (center_pos hx).le

end Circle
end Plaquette
