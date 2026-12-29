module

public import Plaquette.Rectangle
public import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! Two exact crossing levels over the whole rectangle. The root equations
are obtained from two three-dimensional invariant subspaces. -/

@[expose] public section
noncomputable section

namespace Plaquette
namespace Local

structure Levels where
  X : ℝ
  a : ℝ
  c : ℝ
  Y : ℝ
  p : ℝ
  r : ℝ

/-- The middle coordinate of each of the two vectors is one. -/
structure Matches (l : Levels) (U d : ℝ) : Prop where
  parameters : box.has U d
  xlo : 3 ≤ l.X
  xhi : l.X ≤ 6
  ylo : 2 ≤ l.Y
  yhi : l.Y ≤ 4
  s0 : (l.X + U)*l.a - 4 - 2*d*l.c = 0
  s1 : l.X - 2*d - 2*l.a - 2*l.c = 0
  s2 : l.X*l.c - 4 - 2*d*l.a = 0
  b0 : l.Y*l.p - 4 = 0
  b1 : l.Y + U - 3*l.p - l.r = 0
  b2 : (l.Y + 2*U)*l.r - 4 = 0

def detS (U d X : ℝ) := X*(X+U) - 4*d^2
def polyS (U d X : ℝ) := (X-2*d)*detS U d X - 8*(2*X + U + 4*d)
def polyB (U Y : ℝ) := ((Y+U)*Y-12)*(Y+2*U) - 4*Y

variable {U d : ℝ}

theorem bounds_d (h : box.has U d) : d^2 ≤ (13/20)^2 := by
  obtain ⟨_,_,hd,hD⟩ := (box_eq _ _).mp h
  nlinarith

theorem rootS (h : box.has U d) :
    ∃ X : ℝ, X ∈ Set.Icc 3 6 ∧ polyS U d X = 0 := by
  obtain ⟨hu,hU,hd,hD⟩ := (box_eq _ _).mp h
  have hm : polyS U d 3 ≤ 0 := by
    have h' : 3-2*d ≤ 16/5 := by linarith
    have h₁ : detS U d 3 ≤ 3*(3+U) := by unfold detS; nlinarith
    unfold polyS
    linarith [mul_le_mul_of_nonneg_left h₁ (by linarith : 0 ≤ 3-2*d),
      mul_le_mul_of_nonneg_right h' (by linarith : 0 ≤ 3*(3+U))]
  have hp : 0 ≤ polyS U d 6 := by
    have hs : 43 ≤ detS U d 6 := by unfold detS; linarith [bounds_d h]
    have h' : (47/10) ≤ 6-2*d := by linarith
    unfold polyS
    linarith [mul_le_mul h' hs (by norm_num) (by linarith)]
  exact intermediate_value_Icc (f := polyS U d) (by norm_num)
    (by unfold polyS detS; fun_prop) ⟨hm,hp⟩

theorem rootB (h : box.has U d) :
    ∃ Y : ℝ, Y ∈ Set.Icc 2 4 ∧ polyB U Y = 0 := by
  obtain ⟨hu,hU,_,_⟩ := (box_eq _ _).mp h
  have hm : polyB U 2 ≤ 0 := by
    unfold polyB
    linarith [mul_nonpos_of_nonpos_of_nonneg (show (2+U)*2-12 ≤ 0 by linarith)
      (show 0 ≤ 2+2*U by linarith)]
  have hp : 0 ≤ polyB U 4 := by
    unfold polyB
    nlinarith
  exact intermediate_value_Icc (f := polyB U) (by norm_num)
    (by unfold polyB; fun_prop) ⟨hm,hp⟩

theorem detS_pos (h : box.has U d) {X : ℝ} (hx : 3 ≤ X) : 0 < detS U d X := by
  have hu := ((box_eq _ _).mp h).1
  unfold detS
  nlinarith [bounds_d h]

theorem exists_levels (h : box.has U d) : ∃ l : Levels, Matches l U d := by
  obtain ⟨X,⟨hx,hX⟩,fx⟩ := rootS h
  obtain ⟨Y,⟨hy,hY⟩,fy⟩ := rootB h
  have hu := ((box_eq _ _).mp h).1
  have Δ := detS_pos h hx
  have e : 0 < Y+2*U := by linarith
  have ey : 0 < Y := by linarith
  refine ⟨⟨X,(4*X+8*d)/detS U d X, (4*(X+U)+8*d)/detS U d X,
    Y,4/Y,4/(Y+2*U)⟩,h,hx,hX,hy,hY,?_,?_,?_,?_,?_,?_⟩ <;> dsimp only
  · field_simp
    unfold detS
    ring
  · field_simp
    unfold polyS at fx
    linarith
  · field_simp
    unfold detS
    ring
  · field_simp
    ring
  · field_simp
    unfold polyB at fy
    linarith
  · field_simp
    ring

end Local
end Plaquette
