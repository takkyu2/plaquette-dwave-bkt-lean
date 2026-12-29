module

public import Plaquette.MolDuoPrice
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The resolved hop excites both ends and centralizes all disjoint electronic algebras. -/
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

abbrev oneP (L : Rep κ) (l : Levels) := L.atSite (Mol.low l)
abbrev oneH (L : Rep κ) (l : Levels) (U d : ℝ) := L.atSite (base l U d)

theorem highOne (L : Rep κ) (h : Matches l U d) : oneP L l * oneH L l U d = 0 := by
  rw [oneP,oneH,← map_mul,low_base h,map_zero]

theorem first (L R : Rep κ) (l : Levels) : oneP L l * bed2 L R l = bed2 L R l := by
  rw [bed2,oneP,← Matrix.mul_assoc,(L.proj (low_proj _)).idem]

variable (h : Apart L R)
include h

theorem opposite (l : Levels) : bed2 R L l = bed2 L R l := (h.left (low_pass l) _).symm.eq

theorem clear1 (l : Levels) (i : Channel) (t u : Bool) :
    oneP L l * shaft L R i t u * oneP L l = 0 := by
  rw [oneP,shaft,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc,Matrix.mul_assoc,
    (h.left (low_pass l) _).symm.eq,← Matrix.mul_assoc (L.atSite _),
    ← Matrix.mul_assoc _ _ (R.atSite _),← map_mul,← map_mul,Matrix.mul_assoc (Mol.low l),
    field,arm_eq,sub_mul,mul_sub,low_act1,low_act1,sub_zero,map_zero,zero_mul,smul_zero]

theorem clear (l : Levels) : oneP L l * hop2 L R * oneP L l = 0 := by
  simp only [hop2,beam,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_sub,Matrix.sub_mul,
    clear1 h,sub_self,sum_const_zero]

theorem no_hop (l : Levels) : bed2 L R l * hop2 L R * bed2 L R l = 0 := by
  have he : bed2 L R l * oneP L l = bed2 L R l := by
    have ht := congrArg Matrix.transpose (first L R l)
    rwa [transpose_mul,(L.proj (low_proj l)).symm.eq,(bed_ok h l).symm.eq] at ht
  have hh := congrArg (fun X => bed2 L R l * X * bed2 L R l) (clear h l)
  simp only [← Matrix.mul_assoc,he,mul_zero,zero_mul] at hh
  rwa [Matrix.mul_assoc _ (oneP L l) (bed2 L R l),first] at hh

theorem sum_pass (hl : Matches l U d) : Commute (sum2 L R l U d) (oneP L l) := by
  apply Commute.add_left
  · change L.atSite _ * L.atSite _ = L.atSite _ * L.atSite _
    rw [← map_mul,← map_mul,low_base hl,base_low hl]
  exact (h.left (low_pass _) _).symm

theorem move_left (hl : Matches l U d) : oneP L l * move2 L R l U d = 0 := by
  apply vanish_range (sum_ok L R l U d) (move_range h l U d) (sum_pass h hl)
  rw [move_eq h hl,bed2,← Matrix.mul_assoc (hop2 L R),← Matrix.mul_assoc,
    ← Matrix.mul_assoc,clear h,zero_mul]

theorem reverse (hl : Matches l U d) : move2 R L l U d = move2 L R l U d := by
  have he : sum2 R L l U d = sum2 L R l U d := add_comm _ _
  obtain ⟨X,hX⟩ := move_range h l U d
  obtain ⟨Y,hY⟩ := move_range h.symm l U d
  apply sub_eq_zero.mp
  refine in_range_zero (sum_ok L R l U d) ?_ ⟨Y-X,?_⟩
  · rw [Matrix.mul_sub,move_eq h hl,← he,move_eq h.symm hl,
      hop2,beam_rev h,opposite h,sub_self]
  rw [Matrix.mul_sub,hX,← he,hY]

theorem move_right (hl : Matches l U d) : oneP R l * move2 L R l U d = 0 := by
  rw [← reverse h hl,move_left h.symm hl]

theorem move_far (hl : Matches l U d) (h₁ : Apart D L) (h₂ : Apart D R) (A : Op Orb) :
    Commute (D.atSite A) (move2 L R l U d) := by
  apply Commute.symm
  apply commute_range (sum_ok L R l U d) (move_range h l U d)
  · exact ((h₁.right (base_pass l U d) A).add_right (h₂.right (base_pass l U d) A)).symm
  rw [move_eq h hl]
  exact ((beam_far L R h₁ h₂ A).mul_right
    ((h₁.right (low_pass l) A).mul_right (h₂.right (low_pass l) A))).symm

theorem vanish (hl : Matches l U d) : bed2 L R l * move2 L R l U d = 0 := by
  rw [bed2,Matrix.mul_assoc,move_right h hl,mul_zero]

theorem no_energy (hl : Matches l U d) : move2 L R l U d * sum2 L R l U d = 0 := by
  have hh : bed2 L R l * sum2 L R l U d = 0 := by
    change oneP L l * oneP R l * (oneH L l U d + oneH R l U d) = 0
    rw [Matrix.mul_add,Matrix.mul_assoc (oneP L l) _ (oneH R l U d),highOne _ hl,mul_zero,add_zero,
      (h.left (low_pass l) (Mol.low l)).eq,Matrix.mul_assoc,highOne _ hl,mul_zero]
  rw [← move_bed h l U d,Matrix.mul_assoc,hh,mul_zero]

end Duo

end Cellar
end Mol
end Plaquette
