module

public import Plaquette.MolLevels
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Low and excited projections in the seven-site algebra. The number gap holds on the entire complement. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open scoped Plaquette.Seven
open Tensor Matrix

def low (l : Levels) : Op Orb :=
  vecMulVec (sUnit l) (sUnit l) + vecMulVec (bUnit l) (bUnit l)

def high (l : Levels) : Op Orb := 1 - low l

theorem low_proj (l : Levels) : Projection (low l) where
  symm := by rw [IsSymm,low,transpose_add,transpose_vecMulVec,transpose_vecMulVec]
  idem := by
    have e : sUnit l ⬝ᵥ sUnit l = 1 := l.data.u.six.unit
    have f : bUnit l ⬝ᵥ bUnit l = 1 := l.data.u.eight.unit
    simp only [low,add_mul,mul_add,vecMulVec_mul_vecMulVec,e,f,sb,bs,one_smul,zero_smul,
      vecMulVec_zero,add_zero,zero_add]

theorem high_proj (l : Levels) : Projection (high l) := (low_proj l).compl

theorem high_gap {l : Levels} {U d : ℝ} (h : Matches l U d) (x : Vec) :
    gap * (x ⬝ᵥ (high l *ᵥ x)) ≤ x ⬝ᵥ (base l U d *ᵥ x) := by
  rw [← h.first,← h.second,high,sub_mulVec,one_mulVec,low,add_mulVec,vecMulVec_mulVec,
    vecMulVec_mulVec,dotProduct_sub,dotProduct_add,dotProduct_smul,dotProduct_smul]
  change gap * (x ⬝ᵥ x - ((x ⬝ᵥ sUnit l)*(sUnit l ⬝ᵥ x) + (x ⬝ᵥ bUnit l)*(bUnit l ⬝ᵥ x))) ≤ _
  rw [dotProduct_comm x (sUnit l),dotProduct_comm x (bUnit l),
    base,Seven.Prism.energy,sub_mulVec,smul_mulVec,one_mulVec,dotProduct_sub,dotProduct_smul,smul_eq_mul]
  unfold gap sUnit bUnit
  linarith only [l.data.u.toCouple.full x]

theorem low_even (l : Levels) : parity * low l = low l := by
  rw [low,mul_add,mul_vecMulVec,mul_vecMulVec,even_s,even_b]

theorem even_low (l : Levels) : low l * parity = low l := by
  have h := congrArg Matrix.transpose (low_even l)
  rwa [transpose_mul,parity_sym.eq,(low_proj l).symm.eq] at h

theorem Matches.high_base {l : Levels} {U d : ℝ} (h : Matches l U d) :
    high l * base l U d = base l U d := by
  have hb : base l U d * low l = 0 := by
    rw [low,mul_add,mul_vecMulVec,mul_vecMulVec,h.s_zero,h.b_zero]
    simp
  have ht := congrArg Matrix.transpose hb
  rw [transpose_mul,(low_proj l).symm.eq,(sym l U d).eq,transpose_zero] at ht
  rw [high,sub_mul,ht,one_mul,sub_zero]


theorem base_shift (l : Levels) (U d : ℝ) : Shift Seven.total (base l U d) 0 := by
  intro s t e
  by_cases h : s = t
  · rw [h,sub_self]
  rw [base,Seven.Prism.energy,Matrix.sub_apply,Matrix.smul_apply,one_apply_ne h,smul_zero,sub_zero] at e
  exact Seven.total_shift _ _ _ _ _ s t e

theorem num_even : Commute parity numberOp := by
  rw [Commute,SemiconjBy,numberOp,parity,Seven.Prism.string,diagonal_mul_diagonal,diagonal_mul_diagonal]
  congr 1
  ext i; apply mul_comm

end Mol
end Plaquette
