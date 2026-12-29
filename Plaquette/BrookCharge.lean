module

public import Plaquette.BrookDivide
public import Plaquette.BrookFourier
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Control the same quotient with and without a prescribed count. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Brook
open Filter Topology Metric MeasureTheory Cloud
open scoped Interval
variable {f g v u : ℝ → ℂ} {F G : ℂ → ℂ} {x y z c : ℂ} {k n : ℕ}
  {R M A B S T D C d a b t r h p q l : ℝ}

variable {E Z e : ℝ} {F₀ G₀ : ℂ → ℂ}

structure Terms (R M A B E C r h e : ℝ) : Prop where
  width : Span R M r h
  one : h ≤ 1
  small : e ≤ 1/2
  error : 0 ≤ e
  level : 0 < A
  bound : 0 ≤ B
  delta : 0 ≤ E
  tail : 0 ≤ C
  cost : bill E C r ≤ e*(h/3*A)

structure Arc (R M A E C Z : ℝ) (k : ℕ) (F F₀ : ℂ → ℂ) : Prop where
  zpos : 0 < Z
  lower : A*Z ≤ (F₀ 0).re
  center : Input R M k F₀
  free : Continuous F
  clip : Continuous F₀
  rate : ArcFee Z E C F F₀

structure Mate (R B E C Z : ℝ) (F₀ G G₀ : ℂ → ℂ) : Prop where
  free : Continuous G
  clip : Continuous G₀
  smooth : DifferentiableOn ℂ G₀ (Coarse.Sky.disk R)
  norm : ∀ z ∈ Coarse.Sky.disk R, ‖G₀ z‖ ≤ B*‖F₀ z‖
  rate : ArcFee Z E C G G₀

def drift (B e R r : ℝ) := 2*(4*B/R*r+(1+B)*e) + 2*((1+B)*e)

variable (u₀ : Terms R M A B E C r h e) (w : Arc R M A E C Z k F F₀)
  (v₀ : Mate R B E C Z F₀ G G₀)

include u₀ w in
theorem fee :
    bill E C r * Z ≤ e*(pool (wave F₀ k) r).re ∧ E*Z ≤ e*(F₀ 0).re ∧
    0 < (pool (wave F₀ k) r).re := by
  have hp := u₀.width.pos
  have hr := hp.trans_le u₀.width.le
  have hv := u₀.width.lower w.center w.clip
  have hl := mul_le_mul_of_nonneg_left w.lower (by positivity : 0 ≤ h/3)
  have hd : h/3*(F₀ 0).re ≤ (F₀ 0).re :=
    mul_le_of_le_one_left w.center.unit.le (by linarith [u₀.one])
  have hu : bill E C r * Z ≤ e*(h/3*(F₀ 0).re) := by
    refine (mul_le_mul_of_nonneg_right u₀.cost w.zpos.le).trans ?_
    rw [mul_assoc,mul_assoc]
    exact mul_le_mul_of_nonneg_left hl u₀.error
  have he : E ≤ bill E C r := by
    unfold bill
    linarith [u₀.delta,div_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) u₀.tail) hr.le]
  exact ⟨hu.trans (mul_le_mul_of_nonneg_left hv u₀.error),
    (mul_le_mul_of_nonneg_right he w.zpos.le).trans (hu.trans (mul_le_mul_of_nonneg_left hd u₀.error)),
    lt_of_lt_of_le (mul_pos (by positivity) w.center.unit) hv⟩

theorem ArcFee.origin (hx : ArcFee Z E C F F₀) : ‖F 0-F₀ 0‖ ≤ E*Z := by
  simpa [angle] using hx.1 0 (by simpa using Real.pi_pos.le)

include u₀ w v₀ in
theorem charge :
    ‖pool (wave G k) Real.pi / pool (wave F k) Real.pi - G 0/F 0‖ ≤ drift B e R r := by
  obtain ⟨ha,hb,hc⟩ := fee u₀ w
  have h₀ := w.center
  have hs : ‖G₀ 0/F₀ 0‖ ≤ B := by
    rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr (h₀.safe _ (mem_ball_self h₀.radius)))]
    exact v₀.norm _ (mem_ball_self h₀.radius)
  have hp := u₀.width.pos.trans_le u₀.width.le
  have ht := h₀.radius
  have hn := u₀.bound
  have hx := u₀.width.pay u₀.delta u₀.tail w.zpos.le w.free w.clip w.rate k
  have hy := u₀.width.pay u₀.delta u₀.tail w.zpos.le v₀.free v₀.clip v₀.rate k
  have hu := u₀.width.insert h₀ w.clip v₀.clip hn v₀.smooth v₀.norm
  have hf := divide hc u₀.small (by positivity) (hx.trans ha) (hy.trans ha) hs hu
  have hg := divide h₀.unit u₀.small (le_refl (0:ℝ))
    (w.rate.origin.trans hb) (v₀.rate.origin.trans hb) hs (by
      rw [div_mul_cancel₀ _ (h₀.safe _ (mem_ball_self ht)),sub_self,norm_zero,zero_mul])
  rw [zero_add] at hg
  rw [← sub_sub_sub_cancel_right _ _ (G₀ 0/F₀ 0)]
  exact norm_sub_le_of_le hf hg

end Brook
end Plaquette
