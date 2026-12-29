module

public import Plaquette.Lift
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! A four-term two-square Rayleigh trial. The Gram, energy and
off-diagonal overlaps are exact full-space matrix elements. -/

@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Local
open Tensor

def wavePair (t : Five) (s a : Bool) :=
  vecMulVec (wave t s a) (wave t (!s) (!a))

def pairTrial (t : Five) := ∑ s, ∑ a, polarity s • wavePair t s a

theorem wave_side (t : Five) (s a : Bool) (l : Levels) :
    br (wavePair t s a) (side l) = 0 := by
  have he : electrons.mat * wavePair t s a = (3:ℝ) • wavePair t s a := by
    rw [wavePair,mul_vecMulVec,wave_count,smul_vecMulVec]
  exact left_orth he (left_number (s_charge l) (bUnit l)) (by norm_num)

theorem wave_src (t : Five) (s a : Bool) (l : Levels) :
    br (wavePair t s a) (srcSB l) =
      polarity s * aS l (coords t) * aB l (coords t)/2 := by
  rw [srcSB,split_source,sub_br,wave_side,wavePair,middle_eval (wave_dark _ _ _ _) (wave_dark _ _ _ _)]
  cases s <;> cases a <;> simp [profile_wave,polarity] <;> ring

theorem wave_flip (t : Five) (s a : Bool) :
    (wavePair t s a)ᵀ = wavePair t (!s) (!a) := by
  simp only [wavePair,transpose_vecMulVec,Bool.not_not]

theorem wave_sym (t : Five) (s a : Bool) (l : Levels) :
    br (polarity s • wavePair t s a) (symSrc l) =
      aS l (coords t) * aB l (coords t) := by
  rw [symSrc,br_smul,sub_br,← br_move,wave_flip,wave_src,wave_src]
  cases s <;> simp [polarity] <;> ring

theorem trial_overlap (t : Five) (l : Levels) :
    br (pairTrial t) (symSrc l) = 4 * (aS l (coords t) * aB l (coords t)) := by
  simp only [pairTrial,br_sum,wave_sym]
  simp
  ring

theorem wave_joint (l : Levels) (U d : ℝ) (t : Five) (s a u b : Bool) :
    br (polarity s • wavePair t s a) (joint (base l U d) (polarity u • wavePair t u b)) =
    if s = u ∧ a = b then 2*mass t*cost l U d t else 0 := by
  rw [br_smul,joint_smul,smul_br,wavePair,wavePair,joint_rank,add_br,br_tensor,
    br_tensor,wave_inner,wave_inner]
  by_cases h : s = u ∧ a = b
  · obtain ⟨rfl,rfl⟩ := h
    cases s <;> simp [polarity,wave_energy] <;> ring
  · simp [h]

theorem trial_cost (l : Levels) (U d : ℝ) (t : Five) :
    br (pairTrial t) (joint (base l U d) (pairTrial t)) = 8*mass t*cost l U d t := by
  simp only [pairTrial,br_sum]
  simp only [joint_sum,sum_br,wave_joint]
  simp
  ring

end Local
end Plaquette
