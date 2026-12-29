module

public import Plaquette.Embed
public import Plaquette.Leak
public import Plaquette.Parity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The lowering test in the actual one-plaquette Fock representation. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Local
open Wedge

def low (l : Levels) : Op Orb :=
  vecMulVec (sUnit l) (sUnit l) + vecMulVec (bUnit l) (bUnit l)

def high (l : Levels) : Op Orb := 1 - low l

theorem low_act (l : Levels) (x : Vec) : low l *ᵥ x = project l x := by
  rw [low,add_mulVec,vecMulVec_mulVec,vecMulVec_mulVec,project]
  ext i
  simp

theorem low_proj (l : Levels) : Projection (low l) where
  symm := by rw [IsSymm,low,transpose_add,transpose_vecMulVec,transpose_vecMulVec]
  idem := by
    apply ext_of_mulVec_single
    intro i
    rw [← mulVec_mulVec,low_act,low_act,project_twice]

theorem high_proj (l : Levels) : Projection (high l) := (low_proj l).compl

theorem high_gap {l : Levels} {U d : ℝ} (h : Matches l U d) (x : Vec) :
    gap * (x ⬝ᵥ (high l *ᵥ x)) ≤ x ⬝ᵥ (base l U d *ᵥ x) := by
  rw [high,sub_mulVec,one_mulVec,low_act,dotProduct_sub]
  exact h.fock_gap x

theorem low_even (l : Levels) : parity * low l = low l := by
  rw [low,mul_add,mul_vecMulVec,mul_vecMulVec,even_s,even_b]

theorem even_low (l : Levels) : low l * parity = low l := by
  have h := congrArg Matrix.transpose (low_even l)
  rwa [transpose_mul,parity_sym.eq,(low_proj l).symm.eq] at h

theorem Matches.high_base {l : Levels} {U d : ℝ} (h : Matches l U d) :
    high l * base l U d = base l U d := by
  have hb : base l U d * low l = 0 := by
    rw [low,base,mul_add,mul_vecMulVec,mul_vecMulVec,h.s_zero,h.b_zero]
    simp
  have ht := congrArg Matrix.transpose hb
  rw [transpose_mul,(low_proj l).symm.eq,(sym l U d).eq,transpose_zero] at ht
  rw [high,sub_mul,ht,one_mul,sub_zero]

def drop (l : Levels) (i : Fock Orb) : Op Orb :=
  vecMulVec (sUnit l) (Pi.single i 1) * high l

theorem Matches.drop_zero {l : Levels} {U d : ℝ} (h : Matches l U d) (i : Fock Orb) :
    base l U d * drop l i = 0 := by
  rw [drop,← mul_assoc,mul_vecMulVec,base,h.s_zero]
  simp

theorem drop_sq (l : Levels) (i : Fock Orb) :
    (drop l i)ᵀ * drop l i = high l * Matrix.single i i 1 * high l := by
  have he : vecMulVec (Pi.single i (1:ℝ)) (Pi.single i (1:ℝ)) = Matrix.single i i 1 := by
    ext j k
    by_cases e : i = j <;> by_cases f : i = k <;>
      simp [vecMulVec_apply,Matrix.single_apply,Pi.single_apply,e,f,eq_comm]
  rw [drop,transpose_mul,transpose_vecMulVec,(high_proj l).symm.eq,← mul_assoc,
    mul_assoc (high l),vecMulVec_mul_vecMulVec,s_normal,one_smul,he]

theorem drop_all (l : Levels) : ∑ i, (drop l i)ᵀ * drop l i = high l := by
  simp only [drop_sq,← Finset.sum_mul,← Finset.mul_sum,Matrix.sum_single_one,mul_one,
    (high_proj l).idem]

end Local
end Plaquette
