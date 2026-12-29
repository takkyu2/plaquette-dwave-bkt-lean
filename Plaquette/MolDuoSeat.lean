module

public import Plaquette.MolCellGap
public import Plaquette.MolBeam
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Two arbitrary disjoint molecular algebras at the genuine chemical crossing. -/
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

def peg (l : Levels) (a b : Bool) := vecMulVec (Mol.state l a) (Mol.state l b)
def entry (l : Levels) (a : Bool) (x : Vec) := vecMulVec x (Mol.state l a)

theorem peg_even (l : Levels) (a b : Bool) : Commute parity (peg l a b) := by
  rw [Commute,SemiconjBy,peg,mul_vecMulVec,vecMulVec_mul,← mulVec_transpose,
    parity_sym.eq,row_even,row_even]

theorem low_pass (l : Levels) : Commute parity (Mol.low l) :=
  (low_even l).trans (even_low l).symm

theorem base_pass (l : Levels) (U d : ℝ) : Commute parity (base l U d) := by
  ext s t
  rw [parity,Seven.Prism.string,diagonal_mul,mul_diagonal]
  by_cases h : base l U d s t = 0
  · rw [h,mul_zero,zero_mul]
  have h' := (base_shift l U d) s t h
  rw [Seven.total,Seven.total,sub_eq_zero] at h'
  have ht : s.card = t.card := by exact_mod_cast h'
  rw [ht,mul_comm]

theorem low_base (h : Matches l U d) : Mol.low l * base l U d = 0 := by
  have hh := h.high_base
  rwa [Mol.high,sub_mul,one_mul,sub_eq_self] at hh

theorem base_low (h : Matches l U d) : base l U d * Mol.low l = 0 := by
  have ht := congrArg Matrix.transpose (low_base h)
  rwa [transpose_mul,(sym l U d).eq,(low_proj _).symm.eq,transpose_zero] at ht

theorem low_peg (l : Levels) : Mol.low l = ∑ a, peg l a a := by
  rw [Fintype.sum_bool,add_comm]; rfl

theorem low_ket (l : Levels) (a : Bool) : Mol.low l *ᵥ Mol.state l a = Mol.state l a := by
  rw [low_peg,sum_mulVec]
  simp only [peg,vecMulVec_mulVec,norm_state]
  simp

theorem entry_pass (l : Levels) (a : Bool) (x : Vec) : entry l a x * Mol.low l = entry l a x := by
  rw [entry,vecMulVec_mul,← mulVec_transpose,(low_proj _).symm.eq,low_ket]

theorem entry_sq (l : Levels) (x y : Vec) (a b : Bool) :
    (entry l a x)ᵀ * entry l b y = (x ⬝ᵥ y) • peg l a b := by
  rw [entry,entry,transpose_vecMulVec,vecMulVec_mul_vecMulVec,vecMulVec_smul]
  rfl

theorem low_act1 (l : Levels) (i : Orb) (t : Bool) :
    Mol.low l * (act1 t i * Mol.low l) = 0 := by
  have he : Mol.low l * (act1 t i * Mol.low l) = -(Mol.low l * (act1 t i * Mol.low l)) := by
    conv_lhs => lhs; rw [← even_low l]
    rw [Matrix.mul_assoc,← Matrix.mul_assoc parity,parity_act,neg_mul,Matrix.mul_assoc (act1 t i),
      low_even,mul_neg]
  ext u v
  have hv := congrFun (congrFun he u) v
  rw [Matrix.neg_apply] at hv
  rw [Matrix.zero_apply]
  linarith

def bed2 (L R : Rep κ) (l : Levels) := L.atSite (Mol.low l) * R.atSite (Mol.low l)
def sum2 (L R : Rep κ) (l : Levels) (U d : ℝ) := L.atSite (base l U d) + R.atSite (base l U d)

theorem bed_ok (h : Apart L R) (l : Levels) : Projection (bed2 L R l) :=
  projected_mul (L.proj (low_proj l)) (R.proj (low_proj l)) (h.left (low_pass l) _)

theorem sum_ok (L R : Rep κ) (l : Levels) (U d : ℝ) : (sum2 L R l U d).IsSymm :=
  (L.sym (sym ..)).add (R.sym (sym ..))

end Duo

end Cellar
end Mol
end Plaquette
