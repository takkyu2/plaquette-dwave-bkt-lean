module

public import Plaquette.Ray
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Uniform analytic estimate for the d-wave overlap. A single weighted
arithmetic-geometric mean inequality works over the full rectangle. -/

@[expose] public section
noncomputable section
namespace Plaquette
namespace Local

variable {l : Levels} {U d : ℝ}

def amp (l : Levels) := 3*l.p + 2*(l.a+l.c) + l.r

def m0 (l : Levels) := amp l / (Real.sqrt (4*sLen l) * Real.sqrt (4*bLen l))

namespace Matches

theorem elementary (h : Matches l U d) :
    (224 + 112*d - 9*U)/57 ≤ l.X ∧ l.X ≤ 4+2*d-U/8 ∧
    (84-11*U)/22 ≤ l.Y ∧ l.Y ≤ 4-U/2 := by
  have a := h.X_bottom
  have b := h.X_top
  have c := h.Y_bottom
  have e := h.Y_top
  norm_num [xBottom, yBottom, xTop, yTop, Trial.s, Trial.bnd, Plane.eval] at a b c e
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

theorem lineBounds (h : Matches l U d) :
    17/5 ≤ l.X - 2*d ∧ l.X - 2*d ≤ 4 ∧
    9/2 ≤ l.Y + U ∧ l.Y + U ≤ 11/2 ∧
    3 ≤ l.X+2*d ∧ 23/10 ≤ l.Y := by
  obtain ⟨hu,hU,hd,hD⟩ := (box_eq _ _).mp h.parameters
  obtain ⟨h1,h2,h3,h4⟩ := h.elementary
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith

theorem diffS (h : Matches l U d) : 0 ≤ l.c-l.a ∧ l.c-l.a ≤ 2/3 := by
  obtain ⟨hu,hU,_,_⟩ := (box_eq _ _).mp h.parameters
  obtain ⟨h1,h2,_,_,h3,_⟩ := h.lineBounds
  have hv : 0 < 2 * (l.X+2*d) + U := by linarith
  have e : (l.c-l.a)*(2*(l.X+2*d)+U) = U*(l.a+l.c) := by
    linear_combination 2*h.s2 - 2*h.s0
  have h4 : U*(l.a+l.c) ≤ 2*U := by
    nlinarith [h.s1]
  constructor
  · apply nonneg_of_mul_nonneg_left _ hv
    rw [e]
    exact mul_nonneg (by linarith) (by linarith [h.s1])
  · apply le_of_mul_le_mul_right _ hv
    rw [e]
    linarith

theorem diffB (h : Matches l U d) : 0 ≤ l.p-l.r ∧ l.p-l.r ≤ 13/10 := by
  obtain ⟨hu,hU,_,_⟩ := (box_eq _ _).mp h.parameters
  have hy := h.lineBounds.2.2.2.2.2
  have hY := h.elementary.2.2.2
  have hp : 1 ≤ l.p := by nlinarith [h.b0]
  have hr : l.r ≤ 1 := by nlinarith [h.b2]
  have hp' : l.p ≤ 7/4 := by nlinarith [h.b0]
  have hr' : 9/20 ≤ l.r := by nlinarith [h.b2]
  constructor <;> linarith

theorem sLen_id (h : Matches l U d) :
    sLen l = 2 + (l.X - 2*d)^2/8 + (l.c-l.a)^2/2 := by
  have e : l.X - 2*d = 2*l.a+2*l.c := by linarith [h.s1]
  rw [e,sLen,ns]
  ring

theorem bLen_id (h : Matches l U d) :
    bLen l = 4 + (l.Y+U)^2/4 + 3*(l.p-l.r)^2/4 := by
  have e : l.Y + U = 3*l.p+l.r := by linarith [h.b1]
  rw [e,bLen,nb]
  ring

theorem amp_eq (h : Matches l U d) : amp l = (l.X-2*d)+(l.Y+U) := by
  unfold amp
  linarith [h.s1,h.b1]

theorem lower_overlap (h : Matches l U d) : 8/25 < m0 l := by
  have hs : 0 < 4*sLen l := mul_pos (by norm_num) (sLen_pos l)
  have hb : 0 < 4*bLen l := mul_pos (by norm_num) (bLen_pos l)
  have hS := Real.sq_sqrt hs.le
  have hB := Real.sq_sqrt hb.le
  have hmean : Real.sqrt (4*sLen l) * Real.sqrt (4*bLen l) ≤
      2*((5/3)*sLen l+(3/5)*bLen l) := by
    linarith [sq_nonneg (5*Real.sqrt (4*sLen l) - 3*Real.sqrt (4*bLen l))]
  rw [m0,lt_div_iff₀ (by positivity)]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hmean (by norm_num)) ?_
  rw [h.amp_eq,h.sLen_id,h.bLen_id]
  obtain ⟨hx,hX,hy,hY,_,_⟩ := h.lineBounds
  obtain ⟨ha,hc⟩ := h.diffS
  obtain ⟨hp,hr⟩ := h.diffB
  linarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hX),
    mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr hY),
    pow_le_pow_left₀ ha hc 2,pow_le_pow_left₀ hp hr 2]

end Matches
end Local
end Plaquette
