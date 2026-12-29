module

public import Plaquette.Resonance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Rational enclosures of the tuned one-square matrix elements. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Local
open Tensor

theorem tuneSC :
    0.771236 ≤ center.a ∧ center.a ≤ 0.771237 ∧
    1.025639 ≤ center.c ∧ center.c ≤ 1.025640 := by
  obtain ⟨hl,hh⟩ := root2
  obtain ⟨hd,hD,_⟩ := tune
  have hp := detS_pos center_matches.parameters center_matches.xlo
  have ha : 4.828427124 ≤ center.X := by simp only [center]; linarith
  have hb : center.X ≤ 4.828427126 := by simp only [center]; linarith
  have hx : 0.771236 ≤ (4*center.X + 8*tuned) / detS 2 tuned center.X ∧
      (4*center.X + 8*tuned) / detS 2 tuned center.X ≤ 0.771237 ∧
      1.025639 ≤ (4*(center.X+2)+8*tuned) / detS 2 tuned center.X ∧
      (4*(center.X+2)+8*tuned) / detS 2 tuned center.X ≤ 1.025640 := by
    rw [le_div_iff₀ hp,div_le_iff₀ hp,le_div_iff₀ hp,div_le_iff₀ hp]
    unfold detS
    refine ⟨?_,?_,?_,?_⟩ <;> nlinarith only [ha,hb,hd,hD]
  exact hx

theorem tuneBR :
    1.41421356 ≤ center.p ∧ center.p ≤ 1.41421357 ∧
    0.58578643 ≤ center.r ∧ center.r ≤ 0.58578644 := by
  simp only [center]
  refine ⟨?_,?_,?_,?_⟩ <;> linarith [root2.1,root2.2]

theorem tuneS :
    3.64673 ≤ sLen center ∧ sLen center ≤ 3.64675 ∧
    3.59374 ≤ pitchS center ∧ pitchS center ≤ 3.59376 ∧
    3.58201 ≤ longS center ∧ longS center ≤ 3.58204 := by
  obtain ⟨ha,hA,hc,hC⟩ := tuneSC
  unfold sLen ns pitchS longS
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> nlinarith

theorem tuneB :
    10.34314 ≤ bLen center ∧ bLen center ≤ 10.34315 ∧
    4.82842 ≤ pitchB center ∧ pitchB center ≤ 4.82843 := by
  obtain ⟨hp,hP,hr,hR⟩ := tuneBR
  unfold bLen nb pitchB
  refine ⟨?_,?_,?_,?_⟩ <;> nlinarith

theorem tuneM : 0.3428 < m0 center ∧ m0 center < 0.3429 := by
  have hp := sLen_pos center
  have hq := bLen_pos center
  have he : amp center = pitchS center + pitchB center := by
    unfold amp pitchS pitchB
    ring
  obtain ⟨hu,hU,hv,hV,_⟩ := tuneS
  obtain ⟨hw,hW,hy,hY⟩ := tuneB
  have h : 0 < Real.sqrt (4*sLen center) * Real.sqrt (4*bLen center) := by positivity
  rw [m0,he,lt_div_iff₀ h,div_lt_iff₀ h]
  have hs := Real.sq_sqrt (by positivity : 0 ≤ 4*sLen center)
  have hb := Real.sq_sqrt (by positivity : 0 ≤ 4*bLen center)
  have ha : 3.81927 ≤ Real.sqrt (4*sLen center) ∧ Real.sqrt (4*sLen center) ≤ 3.81930 := by
    constructor <;> nlinarith [Real.sqrt_nonneg (4*sLen center)]
  have hc : 6.4321 ≤ Real.sqrt (4*bLen center) ∧ Real.sqrt (4*bLen center) ≤ 6.4322 := by
    constructor <;> nlinarith [Real.sqrt_nonneg (4*bLen center)]
  constructor <;> nlinarith [ha.1,ha.2,hc.1,hc.2]

theorem tuneSB :
    2.159 < br (srcSB center) (srcSB center) ∧ br (srcSB center) (srcSB center) < 2.161 := by
  obtain ⟨hu,hU,hv,hV,_⟩ := tuneS
  obtain ⟨hw,hW,hy,hY⟩ := tuneB
  rw [sb_norm]
  have h : 0 < sLen center * bLen center := by have := sLen_pos center; have := bLen_pos center; positivity
  constructor <;> field_simp <;> nlinarith

end Local
end Plaquette
