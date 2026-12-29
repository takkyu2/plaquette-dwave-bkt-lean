module

public import Plaquette.MolDuoAway
public import Plaquette.MolDuoForm
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! First and second commutators on a pair at zero phase. -/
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

def rotor (L R : Rep κ) (l : Levels) (U d : ℝ) :=
  move2 L R l U d - (move2 L R l U d)ᵀ
def crossing (L R : Rep κ) (l : Levels) :=
  hop2 L R * bed2 L R l + bed2 L R l * hop2 L R
def midway (L R : Rep κ) (l : Levels) :=
  hop2 L R - (1/2:ℝ) • crossing L R l

theorem rotor_skew (L R : Rep κ) (l : Levels) (U d : ℝ) :
    (rotor L R l U d)ᵀ = -rotor L R l U d := by
  rw [rotor,transpose_sub,transpose_transpose,neg_sub]

variable (h : Apart L R)
include h

theorem crossing_sym (l : Levels) : (crossing L R l).IsSymm := by
  rw [IsSymm,crossing,transpose_add,transpose_mul,transpose_mul,(beam_sym h).eq,
    (bed_ok h _).symm.eq,add_comm]

theorem midway_sym (l : Levels) : (midway L R l).IsSymm :=
  (beam_sym h).sub ((crossing_sym h l).smul _)

theorem first_lie (hl : Matches l U d) :
    lie (rotor L R l U d) (sum2 L R l U d) = -crossing L R l := by
  have ha := congrArg Matrix.transpose (move_eq h hl)
  rw [transpose_mul,transpose_mul,(sum_ok ..).eq,(beam_sym h).eq,(bed_ok h _).symm.eq] at ha
  have hb := congrArg Matrix.transpose (no_energy h hl)
  rw [transpose_mul,(sum_ok ..).eq,transpose_zero] at hb
  rw [lie,rotor,Matrix.mul_sub,Matrix.sub_mul,no_energy h hl,ha,move_eq h hl,hb,crossing]
  module

theorem first_cut (l : Levels) : crossing L R l * bed2 L R l = hop2 L R * bed2 L R l := by
  rw [crossing,add_mul,no_hop h,add_zero,Matrix.mul_assoc,(bed_ok h l).idem]

theorem cut_first (l : Levels) : bed2 L R l * crossing L R l = bed2 L R l * hop2 L R := by
  have he := congrArg Matrix.transpose (first_cut h l)
  rwa [transpose_mul,transpose_mul,(bed_ok h l).symm.eq,(crossing_sym h l).eq,(beam_sym h).eq] at he

theorem rotor_cut (hl : Matches l U d) :
    rotor L R l U d * bed2 L R l = move2 L R l U d := by
  have he := congrArg Matrix.transpose (vanish h hl)
  rw [transpose_mul,(bed_ok h l).symm.eq,transpose_zero] at he
  rw [rotor,sub_mul,move_bed h,he,sub_zero]

theorem half (hl : Matches l U d) :
    bed2 L R l * midway L R l * rotor L R l U d * bed2 L R l =
      (1/2:ℝ) • (-link L R l U d) := by
  rw [Matrix.mul_assoc,rotor_cut h hl,midway,mul_sub,Matrix.mul_smul,cut_first h,sub_mul,
    Matrix.smul_mul,move_exchange h hl,link]
  module

theorem second_lie (hl : Matches l U d) :
    bed2 L R l * lie (rotor L R l U d) (midway L R l) * bed2 L R l = link L R l U d := by
  have he := congrArg Matrix.transpose (half h hl)
  rw [transpose_mul,transpose_mul,transpose_mul,transpose_smul,rotor_skew,(bed_ok h l).symm.eq,
    (midway_sym h l).eq,transpose_neg,(link_sym h l U d).eq,neg_mul,mul_neg,
    ← Matrix.mul_assoc,← Matrix.mul_assoc,neg_eq_iff_eq_neg] at he
  rw [lie,mul_sub,sub_mul,← Matrix.mul_assoc (bed2 L R l),← Matrix.mul_assoc (bed2 L R l) (midway L R l),he,
    half h hl]
  module

theorem left_turn (hl : Matches l U d) :
    oneP L l * rotor L R l U d * oneP L l = 0 := by
  have he := congrArg Matrix.transpose (move_left h hl)
  rw [transpose_mul,(L.proj (low_proj l)).symm.eq,transpose_zero] at he
  rw [rotor,mul_sub,move_left h hl,sub_mul,zero_mul,Matrix.mul_assoc,he,mul_zero,sub_zero]

theorem right_turn (hl : Matches l U d) :
    oneP R l * rotor L R l U d * oneP R l = 0 := by
  rw [rotor,← reverse h hl]
  exact left_turn h.symm hl

end Duo

end Cellar
end Mol
end Plaquette
