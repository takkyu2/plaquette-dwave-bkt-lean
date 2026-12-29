module

public import Plaquette.ShortPhase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The difference of adjacent chosen representatives is the prescribed edge field, with no integer ambiguity. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Coarse
open scoped Classical
open Polymer Test
open Height hiding flat

variable {n j k d : ℕ} {X Y : Label n} {o x y : Site n} {P Q : Packet n}
    {F : Batch n} {i l : Bool} {t : ℝ}

variable {s h b r M N : ℝ} {I : Flow n} {φ ψ : Face n} {U : Test.Z n}
    {T : Tagged n → ℂ}

variable {D : Background n} {G : Batch n} {v : State n} {Y₀ : Label n}

namespace Background
open Matrix

theorem short_integer {t : ℝ} (h : Zed t) (hl : |t| < 1) : t = 0 := by
  obtain ⟨m,rfl⟩ := h
  have hi : |m| < 1 := by exact_mod_cast hl
  have := abs_lt.mp hi
  rw [show m = 0 by omega,Int.cast_zero]

theorem back_step (x : Site n) (i : Bool) : R (x-step i-x) ≤ 1 :=
  (March.minus .start i).length

theorem representative (a : D.compatible) (g : D.Tame j o) (x : Site n) :
    ∃ v : ℝ, Zed (v+D.offset x) ∧ (R (x-o) ≤ 150*spanR j → |v+D.offset o| ≤ 1/8) := by
  by_cases he : R (x-o) ≤ 150*spanR j
  · obtain ⟨d,hd,hp⟩ := nearby_walk x o
    obtain ⟨u,hu,hb⟩ := marched a g hp (by omega)
    refine ⟨u,hu,fun _ => hb.trans (le_trans ?_ (limit_small j))⟩
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast show d ≤ 300*spanR j by omega)
      (limit_pos j).le
  exact ⟨-D.offset x,⟨0,by simp⟩,fun h => (he h).elim⟩

variable (a : D.compatible) (g : D.Tame j o)
    (hv : ∀ x, Zed (φ x+D.offset x))
    (hb : ∀ x, R (x-o) ≤ 150*spanR j → |φ x+D.offset o| ≤ 1/8)
include a g hv hb

theorem back_representative (hx : R (x-o) ≤ 149*spanR j) (i : Bool) :
    φ (x-step i) - φ x = turn D.field i x := by
  have hj := span_pos j
  have h₁ := hb x (by omega)
  have h₂ := hb (x-step i) ((chain_dist _ x _).trans
    ((Nat.add_le_add (back_step x i) hx).trans (by omega)))
  have h₃ := (g.bound x (by omega) i).trans (le_trans (le_mul_of_one_le_left
    (limit_pos j).le (show (1:ℝ) ≤ 300*spanR j by
      exact_mod_cast show 1 ≤ 300*spanR j by omega)) (limit_small j))
  apply sub_eq_zero.mp
  apply short_integer
  · convert ((hv (x-step i)).sub (hv x)).sub (compat_turn a x i) using 1
    ring
  rw [abs_lt]; constructor <;> linarith [(abs_le.mp h₁).1,(abs_le.mp h₁).2,
    (abs_le.mp h₂).1,(abs_le.mp h₂).2,(abs_le.mp h₃).1,(abs_le.mp h₃).2]

end Background

end Coarse
end Plaquette
