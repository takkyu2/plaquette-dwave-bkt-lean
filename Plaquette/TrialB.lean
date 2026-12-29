module

public import Plaquette.Uniform
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A single trial vector for the four-four diagonal shift. -/

@[expose] public section
noncomputable section
namespace Plaquette
namespace Local
open Tensor

def A0 (b : ℝ) := 21*b^2/16 - 24*b + 144
def A1 (b : ℝ) := 39*b^2/16 - 8*b + 16

theorem residual_pos {b : ℝ} (hb : 4 < b) (hb' : b ≤ 500) (p r : ℝ) :
    0 ≤ A0 b*p^2 + A1 b*r^2 - 24*(b-4)*p*r := by
  have ha : 0 < A0 b := by
    unfold A0
    linarith [sq_nonneg (b-64/7)]
  have hd : 0 ≤ A0 b*A1 b - 144*(b-4)^2 := by
    have e : A0 b*A1 b - 144*(b-4)^2 =
        3*b/256*((b-10)^2*(273*b-428) + (10032-20*b)) := by
      unfold A0 A1
      ring
    rw [e]
    exact mul_nonneg (by linarith)
      (add_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (by linarith))
  apply nonneg_of_mul_nonneg_right _ ha
  linarith [sq_nonneg (A0 b*p - 12*(b-4)*r),mul_nonneg hd (sq_nonneg r)]

variable {l : Levels} {U d : ℝ}

theorem Matches.pBounds (h : Matches l U d) :
    1 ≤ l.p ∧ l.p ≤ 7/4 ∧ 0 ≤ l.r ∧ l.r ≤ 1 := by
  have hh := ((box_eq _ _).mp h.parameters).1
  have hy := h.lineBounds.2.2.2.2.2
  have hY := h.elementary.2.2.2
  refine ⟨?_,?_,?_,?_⟩ <;> nlinarith [h.b0,h.b2]

theorem Matches.residual (h : Matches l U d) :
    (3*l.p^2-l.r^2)*bLen l + 4*(pitchB l)^2 ≤ 23/16 * (bLen l)^2 := by
  obtain ⟨hp,hP,hr,hR⟩ := h.pBounds
  have hb : 4 < bLen l := by
    unfold bLen nb
    nlinarith [sq_nonneg l.r]
  have hb' : bLen l ≤ 500 := by
    unfold bLen nb
    nlinarith
  have e : (bLen l-4)*(23/16*(bLen l)^2 -
      ((3*l.p^2-l.r^2)*bLen l + 4*(pitchB l)^2)) =
      A0 (bLen l)*l.p^2 + A1 (bLen l)*l.r^2 - 24*(bLen l-4)*l.p*l.r := by
    unfold bLen nb pitchB A0 A1
    ring
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr hb)
  rw [e]
  exact residual_pos hb hb' _ _

theorem Matches.bb_trial (h : Matches l U d) :
    3/4 ≤ 2/3 * br (srcBB l) (srcBB l) -
      1/9 * br (srcBB l) (joint (base l U d) (srcBB l)) := by
  rw [bb_norm,h.bb_energy]
  obtain ⟨hp,_,hr,hR⟩ := h.pBounds
  have hb := bLen_pos l
  have hd : 0 ≤ 3*l.p^2-l.r^2 := by nlinarith
  have hu := ((box_eq _ _).mp h.parameters).2.1
  field_simp
  linarith [h.residual,mul_le_mul_of_nonneg_right hu (mul_nonneg hd hb.le)]

end Local
end Plaquette
