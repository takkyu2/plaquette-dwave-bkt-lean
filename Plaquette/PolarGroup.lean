module

public import Plaquette.PolarCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Price of the modified Casimir on a highest weight. This estimate uses an arbitrary positive group size and handles negative magnetic weights as well. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Crown
open Filter Topology
variable {t w v u x y r q n γ : ℝ}

def radial (n t w x : ℝ) := t/(2*n)*x + n/4*(x/n^2-w^2)^2

theorem radial_eq (hn : 1 ≤ n) (t w u : ℝ) :
    radial n t w (n*u*(n*u+1)) =
       n*(t/2*u^2) + t/2*u + n/4*(u^2-w^2+u/n)^2 := by
  have hh : 0 < n := by linarith
  rw [radial,show n*u*(n*u+1)/n^2-w^2 = u^2-w^2+u/n by field_simp;ring]
  field_simp

theorem Saddle.radial_price (h : Saddle t w) (hn : 1 ≤ n) (hu : |u| ≤ 1/2) :
    n*Real.log (mass (t*u)) - t*u*(n*u) + radial n t w (n*u*(n*u+1)) ≤
      n*gain t w + (t+1) := by
  have h₀ : 0 < n := by linarith
  have ht := h.high
  have hh := mul_le_mul_of_nonneg_left (h.gap hu) h₀.le
  rw [gain] at hh
  rw [radial_eq hn]
  have hv : n*(u/n)^2 ≤ 1 := by
    rw [show n*(u/n)^2=u^2/n by field_simp,div_le_iff₀ h₀]
    nlinarith [abs_le.mp hu]
  have hs := mul_le_mul_of_nonneg_left (sq_nonneg (u^2-w^2-u/n)) h₀.le
  linarith only [hh,hv,hs,mul_nonneg h₀.le (sq_nonneg (u^2-w^2)),ht,
    mul_le_mul_of_nonneg_left (abs_le.mp hu).2 (by linarith : 0 ≤ t)]

theorem Saddle.group_price (h : Saddle t w) (hn : 1 ≤ n) (hx : |x| ≤ n/2)
    (hd : q*Real.exp (t*(x/n)*x) ≤ Real.exp (n*Real.log (mass (t*(x/n))))) :
    q*Real.exp (radial n t w (x*(x+1))) ≤ Real.exp (n*gain t w + (t+1)) := by
  have hn' : 0 < n := by linarith
  have hu : |x/n| ≤ 1/2 := by
    rw [abs_div,abs_of_pos hn',div_le_iff₀ hn'];linarith
  have he := h.radial_price hn hu
  rw [mul_div_cancel₀ _ hn'.ne'] at he
  rw [← le_div_iff₀ (Real.exp_pos _),← Real.exp_sub] at hd
  exact (mul_le_mul_of_nonneg_right hd (Real.exp_pos _).le).trans
    (by rw [← Real.exp_add];exact Real.exp_le_exp.mpr he)

end Crown
end Plaquette
