module

public import Plaquette.TideCount
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Integer slot counts leaving time for all unmarked tails. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Surface
namespace Tide
open Crystal Crystal.Canopy
open Crystal.Flow (length length_pos)
set_option synthInstance.maxSize 4096
variable {g β u w b V : ℝ} {n d R m : ℕ}

structure Slots (V u g β : ℝ) (R m : ℕ) : Prop where
  blocks : 0 < R
  many : 10^20 ≤ m
  fit : 80*((R*m:ℕ):ℝ) + 4176 ≤ β/u
  upper : β/u ≤ 160*((R*m:ℕ):ℝ)
  atLeast : 6*10^25 ≤ m*u*g^2
  atMost : m*u*g^2 ≤ V/10^13
  short : V ≤ (32*10^13)*(m*u*g^2) ∨ R = 1

theorem Count.slots (h : Count V (β*g^2) R) (hb : 0 < β) (hu : 0 < u)
    (ht : u*g^2 ≤ 1) : ∃ m, Slots V u g β R m := by
  let x := β/(160*R*u)
  let m := ⌈x⌉₊
  have hr : (0:ℝ) < R := by exact_mod_cast h.pos
  have h₁ : (1:ℝ) ≤ R := by exact_mod_cast h.pos
  have hx : 0 < x := by unfold x; positivity
  have hm : x ≤ m := Nat.le_ceil _
  have he : (m:ℝ) < x + 1 := Nat.ceil_lt_add_one hx.le
  obtain ⟨hlo,hhi,hl⟩ := h.raw hu
  change 6*10^25 ≤ x*u*g^2 at hlo
  change x*u*g^2 ≤ V/(16*10^13) at hhi
  have hx' : 6*10^25 ≤ x := hlo.trans (by rw [mul_assoc];exact mul_le_of_le_one_right hx.le ht)
  have hc : x*u*g^2 ≤ m*u*g^2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm hu.le) (sq_nonneg _)
  have hβ : β/u = 160*R*x := by unfold x; field_simp
  refine ⟨m,h.pos,?_,?_,?_,hlo.trans hc,?_,?_⟩
  · have : (10:ℝ)^20 ≤ m := by linarith only [hx',hm]
    exact_mod_cast this
  · rw [Nat.cast_mul,hβ]
    linarith only [mul_le_mul_of_nonneg_left hx' hr.le,mul_lt_mul_of_pos_left he hr,h₁]
  · rw [Nat.cast_mul,hβ,← mul_assoc]
    exact mul_le_mul_of_nonneg_left hm (by positivity)
  · have hi : m*u*g^2 ≤ (x+1)*u*g^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he.le hu.le) (sq_nonneg _)
    linarith only [hlo,hhi,ht,hi]
  · exact hl.imp_left fun hh => hh.trans (mul_le_mul_of_nonneg_left hc (by norm_num))

end Tide
end Surface
end Plaquette
