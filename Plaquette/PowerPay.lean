module

public import Plaquette.AmplifyTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The same allowance pays the first, second and third powers of the inverse disk radius. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Test
open Height

variable {n : ℕ} {X Y : Label n} {a j k : ℕ} {s h M N : ℝ} {z w : Tagged n}
variable {m l : ℤ} {I J : Flow n} {η ξ : Face n} {p q u v : ℝ}
variable {o : Site n} {b : ℝ} {T : Tagged n → ℂ}

def token (h b : ℝ) := 600000000/h/b

theorem token_pos (hh : 0 < h) (hb : 0 < b) : 0 < token h b := by
  unfold token; positivity

theorem exp_times {x : ℝ} (hx : 0 ≤ x) (hh : 0 < h) (hu : h ≤ 1) :
    1 + x ≤ 6/h*Real.exp (h*x/6) := by
  apply le_of_mul_le_mul_right _ (Real.exp_pos (h*x/6))
  rw [mul_assoc,← Real.exp_add,show h*x/6+h*x/6=h*x/3 by ring]
  exact pay_exp hx hh hu

theorem pay_power (g : Zoom n j k b) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hh : 0 < h) (hu : h ≤ 1) {a : ℕ} (ha : a ≤ 3) :
    Real.exp (h*(p+q)/2)*barrier (outlay p q) b ^ a ≤
      Real.exp (h*(p+q))*token h b ^ a := by
  have hb := g.pos
  have hv : barrier (outlay p q) b ≤ token h b * Real.exp (h*(p+q)/6) :=
    (barrier_upper g hp hq).trans ((div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (exp_times (add_nonneg hp hq) hh hu) (by positivity))
      hb.le).trans_eq (by rw [token]; ring))
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (barrier_pos g (show 0 ≤ outlay p q by unfold outlay; positivity)).le hv a)
      (Real.exp_pos _).le).trans ?_
  rw [mul_pow,mul_comm (_ ^ a),← Real.exp_nat_mul,← mul_assoc,← Real.exp_add]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg (token_pos hh hb).le _)
  apply Real.exp_le_exp.mpr
  have hd : (a:ℝ) ≤ 3 := by exact_mod_cast ha
  linarith only [mul_le_mul_of_nonneg_right hd (show 0 ≤ h*(p+q) by positivity)]

end Test
end Plaquette
