module

public import Plaquette.SineProbe
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! Lower bound on the loss of vacuum overlap from slow motion between the two layers. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Surface
open Tensor Mirror
open scoped Kronecker


namespace Phase
variable {I : Type} [Fintype I]


variable {r j x : I → ℝ} {S T : Sq I} {u p z a b : ℝ}

structure Control (T S : Sq I) (x : I → ℝ) (a b z : ℝ) : Prop where
  one : Small (S *ᵥ x) a z
  two : Small (Sᵀ *ᵥ x) a z
  three : Small (Tᵀ *ᵥ x) a z
  gap : Small ((T-S) *ᵥ x) b z
  back : Small ((T-S)ᵀ *ᵥ x) b z

theorem Bridge.upper (h : Bridge r j x T S) (hc : Control T S x a b z)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hz : 0 ≤ z) (α : ℝ) :
    Real.sin α * ((cs α j*x) ⬝ᵥ ((T*S)ᵀ *ᵥ x)) ≤
      2*a*b*z + |Real.cos α-1| *(a^2*z) := by
  have hs : Small (r * (S *ᵥ x)) a z := le_trans (h.right.mass h.quiet).le hc.one
  have ht : Small (r * (Sᵀ *ᵥ x)) a z := le_trans (h.right.tr.mass h.quiet).le hc.two
  have he := ((hc.three.sin α j).pair hs ha ha hz)
  have hmul := mul_le_mul_of_nonneg_left he (abs_nonneg (Real.cos α - 1))
  rw [← abs_mul] at hmul
  rw [h.sine]
  linarith only [(le_abs_self _).trans ((hc.back.sin α j).pair hs hb ha hz),
    (le_abs_self _).trans ((ht.sin α j).pair hc.gap ha hb hz),(le_abs_self _).trans hmul]


theorem budget (hu : 0 < u) (hi : u ≤ 0.001) (hp : 0.0288 ≤ p) (hz : 0 < z) :
    2*Real.sqrt (1.01*p)*(0.162*u)*z +
      |Real.cos (4*u)-1| *((Real.sqrt (1.01*p))^2*z) <
      Real.sin (4*u)*(0.55*p*z) := by
  have hp₀ : 0 < p := by linarith only [hp]
  have hs : Real.sqrt (1.01*p) ≤ 6*p :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by linarith only [mul_le_mul_of_nonneg_right hp hp₀.le,hp₀]⟩
  obtain ⟨ht,hc⟩ := small_angle hu hi
  rw [Real.sq_sqrt (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hs (show 0 ≤ u*z by positivity),
    mul_le_mul_of_nonneg_right ht (show 0 ≤ p*z by positivity),
    mul_le_mul_of_nonneg_right hc (show 0 ≤ p*z by positivity),
    mul_le_mul_of_nonneg_right hi (show 0 ≤ p*z*u by positivity),
    show 0 < p*z*u by positivity]

theorem Bridge.winding (h : Bridge r j x T S)
    (hu : 0 < u) (hi : u ≤ 0.001) (hp : 0.0288 ≤ p) (hz : 0 < z)
    (hc : Control T S x (Real.sqrt (1.01*p)) (0.162*u) z)
    (hd : Small ((T*S)ᵀ *ᵥ x) 31 z)
    (ht : (p-0.0001)*z ≤ x ⬝ᵥ ((T*S) *ᵥ x)) :
    0.00041^2*z < 2*(size x - x ⬝ᵥ (cs (4*u) j*x)) := by
  by_contra! hh
  have hm : Small (x - cs (4*u) j*x) 0.00041 z := (missing _ _ _).trans hh
  have he := (abs_le.mp (hm.pair hd (by norm_num) (by norm_num) hz.le)).2
  rw [sub_dotProduct,dotProduct_comm x,transpose_dot] at he
  have hk : 0.55*p*z ≤ (cs (4*u) j*x) ⬝ᵥ ((T*S)ᵀ *ᵥ x) := by
    linarith only [he,ht,mul_le_mul_of_nonneg_right hp hz.le,hz]
  have hs : 0 ≤ Real.sin (4*u) := by linarith only [(small_angle hu hi).1,hu]
  exact (not_le_of_gt (budget hu hi hp hz)) ((mul_le_mul_of_nonneg_left hk hs).trans
    (h.upper hc (by positivity) (by positivity) hz.le (4*u)))

end Phase

end Surface
end Plaquette
