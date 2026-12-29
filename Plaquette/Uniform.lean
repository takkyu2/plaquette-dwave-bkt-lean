module

public import Plaquette.Moments
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Uniform bound on the antisymmetric source norm, by two one-dimensional
concavity arguments. The estimates include the boundary of the rectangle. -/

@[expose] public section
noncomputable section
namespace Plaquette
namespace Local
open Tensor

variable {l : Levels} {U d : ℝ}

theorem Matches.pitch (h : Matches l U d) :
    17/5 ≤ pitchS l ∧ pitchS l ≤ 4 ∧ 9/2 ≤ pitchB l ∧ pitchB l ≤ 11/2 := by
  unfold pitchS pitchB
  obtain ⟨h1,h2,h3,h4,_⟩ := h.lineBounds
  refine ⟨?_,?_,?_,?_⟩ <;> linarith [h.s1,h.b1]

theorem Matches.tighterS (h : Matches l U d) : l.c-l.a ≤ 3/5 := by
  obtain ⟨hu,hU,hd,_⟩ := (box_eq _ _).mp h.parameters
  obtain ⟨h1,h2,_,_,h3,_⟩ := h.lineBounds
  have hv : 0 < 2 * (l.X+2*d) + U := by linarith
  have e : (l.c-l.a)*(2*(l.X+2*d)+U) = U*(l.a+l.c) := by
    linear_combination 2*h.s2 - 2*h.s0
  apply le_of_mul_le_mul_right _ hv
  rw [e]
  linarith [mul_nonneg (sub_nonneg.mpr hU) (show 0 ≤ l.a+l.c-3/5 by linarith [h.s1]),h.s1]

theorem Matches.tighterB (h : Matches l U d) : l.p-l.r ≤ 5/4 := by
  obtain ⟨hu,hU,_⟩ := (box_eq _ _).mp h.parameters
  have hy := h.elementary.2.2.1
  have hv : 0 < l.Y*(l.Y+2*U) := mul_pos (by linarith) (by linarith)
  have e : (l.p-l.r)*(l.Y*(l.Y+2*U)) = 8*U := by
    linear_combination (l.Y+2*U)*h.b0 - l.Y*h.b2
  apply le_of_mul_le_mul_right _ hv
  rw [e]
  have hq := mul_le_mul hy (add_le_add_left hy (2*U)) (show 0 ≤ _ by linarith)
    (show 0 ≤ l.Y by linarith)
  linarith [mul_nonneg (sub_nonneg.mpr hU) (show 0 ≤ U+3 by linarith)]

def upperS (t : ℝ) := 2 + t^2/8 + (3/5)^2/2
def upperB (v : ℝ) := 4 + v^2/4 + 3*(5/4)^2/4
def margin (t v : ℝ) := v^2+6*v*t+t^2 - 333/100 * upperS t * upperB v

theorem marginB {t v : ℝ} (hv : 9/2 ≤ v) (hV : v ≤ 11/2)
    (ha : 0 ≤ margin t (9/2)) (hb : 0 ≤ margin t (11/2)) :
    0 ≤ margin t v := by
  have hp : 0 ≤ 333/400 * upperS t - 1 := by
    unfold upperS
    linarith [sq_nonneg t]
  have he : margin t v = (11/2-v)*margin t (9/2) + (v-9/2)*margin t (11/2) +
      (333/400 * upperS t - 1)*(v-9/2)*(11/2-v) := by
    unfold margin upperB
    ring
  rw [he]
  have hm := sub_nonneg.mpr hv
  have hn := sub_nonneg.mpr hV
  exact add_nonneg (add_nonneg (mul_nonneg hn ha) (mul_nonneg hm hb))
    (mul_nonneg (mul_nonneg hp hm) hn)

theorem margin_all {t v : ℝ} (ht : 17/5 ≤ t) (hT : t ≤ 4)
    (hv : 9/2 ≤ v) (hV : v ≤ 11/2) : 0 ≤ margin t v := by
  have ha : 0 ≤ margin (17/5) v :=
    marginB hv hV (by norm_num [margin,upperS,upperB]) (by norm_num [margin,upperS,upperB])
  have hb : 0 ≤ margin 4 v :=
    marginB hv hV (by norm_num [margin,upperS,upperB]) (by norm_num [margin,upperS,upperB])
  have hp : 0 ≤ 333/800 * upperB v - 1 := by
    unfold upperB
    linarith [sq_nonneg v]
  have he : margin t v = 5/3 * ((4-t)*margin (17/5) v + (t-17/5)*margin 4 v) +
      (333/800 * upperB v - 1)*(t-17/5)*(4-t) := by
    unfold margin upperS
    ring
  rw [he]
  have hm := sub_nonneg.mpr ht
  have hn := sub_nonneg.mpr hT
  exact add_nonneg (mul_nonneg (by norm_num)
    (add_nonneg (mul_nonneg hn ha) (mul_nonneg hm hb))) (mul_nonneg (mul_nonneg hp hm) hn)

theorem Matches.lenS (h : Matches l U d) : sLen l ≤ upperS (pitchS l) := by
  have he : l.X-2*d = pitchS l := by unfold pitchS; linarith [h.s1]
  rw [h.sLen_id,he,upperS]
  linarith [pow_le_pow_left₀ h.diffS.1 h.tighterS 2]

theorem Matches.lenB (h : Matches l U d) : bLen l ≤ upperB (pitchB l) := by
  have he : l.Y+U = pitchB l := by unfold pitchB; linarith [h.b1]
  rw [h.bLen_id,he,upperB]
  linarith [pow_le_pow_left₀ h.diffB.1 h.tighterB 2]

theorem Matches.anti_bound (h : Matches l U d) :
    br (antiSrc l) (antiSrc l)/2 ≤ 67/100 := by
  obtain ⟨ht,hT,hv,hV⟩ := h.pitch
  have ha := margin_all ht hT hv hV
  unfold margin at ha
  rw [anti_norm,sub_le_comm,le_div_iff₀ (mul_pos (sLen_pos l) (bLen_pos l))]
  linarith [mul_le_mul h.lenS h.lenB (bLen_pos l).le ((sLen_pos l).le.trans h.lenS)]

end Local
end Plaquette
