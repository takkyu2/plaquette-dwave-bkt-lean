module

public import Plaquette.TurnField
public import Plaquette.IntHeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Choose representatives of the dual height near a given point by short paths. -/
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

def compatible (D : Background n) := Whole (D.field+rot D.offset)

def limit (j : ℕ) := 1/10000*(lengthR j)⁻¹

structure Tame (D : Background n) (j : ℕ) (o : Site n) : Prop where
  bound : ∀ x, R (x-o) ≤ 300*spanR j → ∀ i, |turn D.field i x| ≤ limit j
  next : ∀ x, R (x-o) ≤ 150*spanR j → ∀ i l,
    |turn D.field i (x-step l) - turn D.field i x| ≤ limit j*(lengthR j)⁻¹

theorem limit_pos (j : ℕ) : 0 < limit j := by
  have := lengthR_pos j; unfold limit; positivity

theorem limit_small (j : ℕ) : (300*spanR j:ℝ) * limit j ≤ 1/8 := by
  have := lengthR_pos j
  change 300*lengthR j * (1/10000*(lengthR j)⁻¹) ≤ 1/8
  field_simp
  norm_num

theorem compat_turn (a : D.compatible) (x : Site n) (i : Bool) :
    Zed (turn D.field i x + (D.offset (x-step i)-D.offset x)) := by
  rw [← turn_rot]
  cases i
  · exact a true x
  obtain ⟨m,hm⟩ := a false x
  refine ⟨-m,?_⟩
  simp [turn,hm,add_comm]

variable (a : D.compatible) (g : D.Tame j o)
include a g

theorem marched (p : March o x d) (hp : d ≤ 300*spanR j) :
    ∃ v : ℝ, Zed (v+D.offset x) ∧ |v+D.offset o| ≤ (d:ℝ)*limit j := by
  induction p with
  | start => exact ⟨-D.offset o,⟨0,by simp⟩,by simp⟩
  | @plus x d p i ih =>
    obtain ⟨v,hv,hv'⟩ := ih (by omega)
    have h₁ := compat_turn a (x+step i) i
    rw [add_sub_cancel_right] at h₁
    have h₂ := g.bound _ ((p.plus i).length.trans hp) i
    refine ⟨v-turn D.field i (x+step i),?_,?_⟩
    · convert hv.sub h₁ using 1
      ring
    rw [sub_add_eq_add_sub,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact (abs_sub ..).trans (add_le_add hv' h₂)
  | @minus x d p i ih =>
    obtain ⟨v,hv,hv'⟩ := ih (by omega)
    obtain ⟨u,hu⟩ := hv
    obtain ⟨w,hw⟩ := compat_turn a x i
    have h₂ := g.bound x (p.length.trans (by omega)) i
    refine ⟨v+turn D.field i x,⟨u+w,?_⟩,?_⟩
    · rw [Int.cast_add,hu,hw];ring
    rw [add_right_comm,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact (abs_add_le ..).trans (add_le_add hv' h₂)

end Background

end Coarse
end Plaquette
