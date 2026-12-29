module

public import Plaquette.MolDuoAction
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The single unmatched plate eliminates every mixed second-order term. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open scoped Plaquette.Seven
open Plaquette.Cellar

namespace Cellar
open Matrix NormedSpace Tensor Plaquette.Lattice Crown Filter Topology
open scoped Matrix.Norms.L2Operator
variable {ι κ α : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

variable {J : Type} [Fintype J] [DecidableEq J]
open scoped Kronecker

variable {l : Levels} {d U : ℝ}

variable {M : Tag J → Rep κ} {i j : Tag J} {A B : Op Orb} {X Y : Sq κ}

namespace Duo
variable {L R D F : Rep κ} {v w : Labels} {g β b γ : ℝ}

omit [DecidableEq κ] in
theorem kill {P Q : Sq κ} (h₁ : P*Q=P) (h₂ : Q*P=P) (hz : Q*X*Q=0)
    (hy : Commute Q Y) : P * lie X Y * P = 0 := by
  have he : Q * lie X Y * Q = 0 := by
    rw [lie,mul_sub,sub_mul,← Matrix.mul_assoc,Matrix.mul_assoc _ Y Q,← hy.eq,
      ← Matrix.mul_assoc,hz,zero_mul,← Matrix.mul_assoc,hy.eq,Matrix.mul_assoc Y,
      Matrix.mul_assoc Y,hz,mul_zero,sub_zero]
  calc
    _ = (P*Q) * lie X Y * (Q*P) := by rw [h₁,h₂]
    _ = _ := by rw [Matrix.mul_assoc P,Matrix.mul_assoc P,← Matrix.mul_assoc _ Q P,he,zero_mul,mul_zero]

theorem edge_zero (h : Apart L R) (hl : Matches l U d) {P : Sq κ}
    (h₁ : P * oneP L l = P) (h₂ : oneP L l * P = P) (hy : Commute (oneP L l) Y) :
    P * lie (rotor L R l U d) Y * P = 0 :=
  kill h₁ h₂ (left_turn h hl) hy

theorem other_zero (h : Apart L R) (hl : Matches l U d) {P : Sq κ}
    (h₁ : P * oneP R l = P) (h₂ : oneP R l * P = P) (hy : Commute (oneP R l) Y) :
    P * lie (rotor L R l U d) Y * P = 0 :=
  kill h₁ h₂ (right_turn h hl) hy

theorem clear_far (h₁ : Apart D L) (h₂ : Apart D R) (l : Levels) (A : Op Orb) :
    Commute (D.atSite A) (midway L R l) := by
  have ht := beam_far L R h₁ h₂ A
  have hp := (h₁.right (low_pass l) A).mul_right (h₂.right (low_pass l) A)
  exact ht.sub_right (((ht.mul_right hp).add_right (hp.mul_right ht)).smul_right _)

theorem rotor_far (h : Apart L R) (hl : Matches l U d)
    (h₁ : Apart D L) (h₂ : Apart D R) (A : Op Orb) :
    Commute (D.atSite A) (rotor L R l U d) := by
  have hh := commute_tr (move_far h hl h₁ h₂ Aᵀ)
  rw [D.tr,transpose_transpose] at hh
  exact (move_far h hl h₁ h₂ A).sub_right hh

theorem equal_edge (h : Apart L R) (hl : Matches l U d) {P : Sq κ}
    (h₁ : P * oneP L l = P) (h₂ : P * oneP R l = P)
    (h₃ : oneP L l * P = P) (h₄ : oneP R l * P = P) :
    P * lie (rotor L R l U d) (midway L R l) * P = P * link L R l U d * P := by
  rw [← second_lie h hl,← Matrix.mul_assoc P,← Matrix.mul_assoc P,bed2,← Matrix.mul_assoc P,
    h₁,h₂,Matrix.mul_assoc _ (oneP L l * oneP R l) P,Matrix.mul_assoc (oneP L l),h₄,h₃]

theorem edge_first (h : Apart L R) (l : Levels) {P : Sq κ}
    (h₁ : oneP L l * P = P) (h₂ : oneP R l * P = P) :
    (hop2 L R + -crossing L R l) * P = 0 := by
  have he : bed2 L R l * P = P := by rw [bed2,Matrix.mul_assoc,h₂,h₁]
  conv => lhs; rhs; rw [← he]
  rw [← Matrix.mul_assoc,add_mul,neg_mul,first_cut h,add_neg_cancel,zero_mul]

theorem rotor_cost (h : Apart L R) (hl : Matches l U d) : ‖rotor L R l U d‖ ≤ 800 := by
  exact (minus_cap (move_cost h hl) ((norm_tr _).le.trans (move_cost h hl))).trans (by norm_num)

end Duo

end Cellar
end Mol
end Plaquette
