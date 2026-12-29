module

public import Plaquette.Exchange
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! The particular point of exact local degeneracy at chemical potential
one. All displayed decimals here and below are rationals. -/
@[expose] public section
noncomputable section
namespace Plaquette
namespace Local

def cubic (d : ℝ) := d^3 - (1+Real.sqrt 2)*d^2 -
  (8+3*Real.sqrt 2)*d + 4+3*Real.sqrt 2

theorem root2 : 1.414213562 ≤ Real.sqrt 2 ∧ Real.sqrt 2 ≤ 1.414213563 := by
  constructor <;> nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num),
    Real.sqrt_nonneg (2:ℝ)]

theorem cubic_drop {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (h : a < b) :
    cubic b < cubic a := by
  have e : cubic a - cubic b =
      (b-a) * (8+3*Real.sqrt 2 + (1+Real.sqrt 2)*(a+b) - (a^2+a*b+b^2)) := by
    unfold cubic; ring
  apply sub_pos.mp
  rw [e]
  refine mul_pos (sub_pos.mpr h) ?_
  have ht : 0 ≤ (1+Real.sqrt 2)*(a+b) :=
    mul_nonneg (by positivity) (by linarith)
  nlinarith [root2.1]

theorem cubic_unique : ∃! d : ℝ, d ∈ Set.Ioo 0.61 0.62 ∧ cubic d = 0 := by
  have hl : cubic 0.6173374 ≥ 0 := by unfold cubic; linarith [root2.1,root2.2]
  have hh : cubic 0.6173375 ≤ 0 := by unfold cubic; linarith [root2.1,root2.2]
  obtain ⟨d,⟨hd,hD⟩,he⟩ := intermediate_value_Icc' (f := cubic) (by norm_num)
    (by unfold cubic; fun_prop) ⟨hh,hl⟩
  refine ⟨d,⟨⟨by linarith,by linarith⟩,he⟩,?_⟩
  rintro e ⟨⟨hl,hh⟩,hf⟩
  rcases lt_trichotomy e d with h|h|h
  · linarith [cubic_drop (by linarith) (by linarith) h]
  · exact h
  · linarith [cubic_drop (by linarith) (by linarith) h]

def tuned : ℝ := cubic_unique.exists.choose

theorem tune : 0.6173374 ≤ tuned ∧ tuned ≤ 0.6173375 ∧ cubic tuned = 0 := by
  have he : tuned ∈ Set.Ioo 0.61 0.62 ∧ cubic tuned = 0 := cubic_unique.exists.choose_spec
  obtain ⟨⟨hl,hh⟩,hf⟩ := he
  refine ⟨?_,?_,hf⟩
  · by_contra! h
    have ht := cubic_drop (by linarith) (by norm_num) h
    have hg : cubic 0.6173374 ≥ 0 := by unfold cubic; linarith [root2.1,root2.2]
    linarith
  · by_contra! h
    have ht := cubic_drop (by norm_num) (by linarith) h
    have hg : cubic 0.6173375 ≤ 0 := by unfold cubic; linarith [root2.1,root2.2]
    linarith

def center : Levels :=
  let X := 2 + 2 * Real.sqrt 2
  let D := detS 2 tuned X
  ⟨X,(4*X+8*tuned)/D,(4*(X+2)+8*tuned)/D,
   2*Real.sqrt 2,Real.sqrt 2,2-Real.sqrt 2⟩

theorem center_mu : mu center.X center.Y = 1 := by unfold mu center; dsimp; ring
theorem center_min : bottom center.X center.Y = -4-2*Real.sqrt 2 := by
  unfold bottom center; dsimp; ring

theorem center_eq : polyS 2 tuned (2+2*Real.sqrt 2) = 0 := by
  have hr := Real.sq_sqrt (show 0 ≤ (2:ℝ) by norm_num)
  have he := tune.2.2
  unfold cubic at he
  unfold polyS detS
  linear_combination 8*he + (8*Real.sqrt 2+32-8*tuned)*hr

theorem center_matches : Matches center 2 tuned := by
  obtain ⟨hd,hD,_⟩ := tune
  obtain ⟨hr,hR⟩ := root2
  have hp : box.has 2 tuned := (box_eq _ _).mpr ⟨by norm_num,by norm_num,
    by linarith,by linarith⟩
  have hx : 3 ≤ 2+2*Real.sqrt 2 := by linarith
  have ht := detS_pos hp hx
  have hs := Real.sq_sqrt (show 0 ≤ (2:ℝ) by norm_num)
  refine ⟨hp,hx,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> simp only [center]
  · linarith
  · linarith
  · linarith
  · generalize 2+2*Real.sqrt 2 = X at ht ⊢
    field_simp; unfold detS; ring
  · have he := center_eq
    unfold polyS at he
    generalize 2+2*Real.sqrt 2 = X at ht he ⊢
    field_simp
    linarith
  · generalize 2+2*Real.sqrt 2 = X at ht ⊢
    field_simp; unfold detS; ring
  · nlinarith
  · ring
  · nlinarith

end Local
end Plaquette
