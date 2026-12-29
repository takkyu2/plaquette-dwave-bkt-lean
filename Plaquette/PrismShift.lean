module

public import Plaquette.PrismNorm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! The shifted inverse and its Cayley transform on the entire one-molecule space. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Seven
open Tensor Matrix
namespace Prism

structure Clean (K : Op Orb) : Prop where
  symm : K.IsSymm
  psd (v : Vec) : 0 ≤ v ⬝ᵥ (K *ᵥ v)

def raise (K : Op Orb) (a : ℝ) := K + a • (1 : Op Orb)

variable {K : Op Orb} {a : ℝ} (p : Clean K) (ha : 0 < a)
include p ha

omit ha in
theorem lower (v : Vec) : a * (v ⬝ᵥ v) ≤ v ⬝ᵥ (raise K a *ᵥ v) := by
  rw [raise,add_mulVec,smul_mulVec,one_mulVec,dotProduct_add,dotProduct_smul,smul_eq_mul]
  exact le_add_of_nonneg_left (p.psd _)

theorem onto : Function.Surjective (raise K a).mulVecLin := by
  apply LinearMap.injective_iff_surjective.mp
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro x hx
  have q := lower p (a:=a) x
  rw [mulVecLin_apply] at hx
  rw [hx,dotProduct_zero] at q
  exact dotProduct_self_eq_zero.mp ((nonpos_of_mul_nonpos_right q ha).antisymm (quad_self _))

def R (p : Clean K) (ha : 0 < a) : Op Orb :=
  Matrix.of fun i j => Classical.choose (onto p ha ((1:Op Orb).col j)) i

theorem right : raise K a * R p ha = 1 := by
  ext i j
  exact congrFun (Classical.choose_spec (onto p ha ((1:Op Orb).col j))) i

theorem R_symm : (R p ha).IsSymm := by
  have g := congrArg Matrix.transpose (right p ha)
  rw [transpose_mul,show (raise K a)ᵀ = raise K a by
    rw [raise,transpose_add,transpose_smul,transpose_one,p.symm.eq],transpose_one] at g
  rw [IsSymm]
  calc
    _ = (R p ha)ᵀ * (raise K a * R p ha) := by rw [right,mul_one]
    _ = _ := by rw [← Matrix.mul_assoc,g,one_mul]

theorem left : R p ha * raise K a = 1 := by
  have g := congrArg Matrix.transpose (right p ha)
  rwa [transpose_mul,(R_symm p ha).eq,show (raise K a)ᵀ = raise K a by
    rw [raise,transpose_add,transpose_smul,transpose_one,p.symm.eq],transpose_one] at g

theorem K_R : K * R p ha = 1 - a • R p ha := by
  have h := right p ha
  rw [raise,add_mul,Matrix.smul_mul,one_mul] at h
  exact eq_sub_of_add_eq h

theorem R_K : R p ha * K = 1 - a • R p ha := by
  have h := left p ha
  rw [raise,mul_add,Matrix.mul_smul,mul_one] at h
  exact eq_sub_of_add_eq h

theorem estimate {x : Vec} {r : ℝ}
    (k : Size (raise K a *ᵥ x) (a*r)) : Size x r := by
  have u := lower p (a:=a) x
  have y := (pow_le_pow_left₀ (mul_nonneg ha.le (quad_self x)) u 2).trans
    ((cs _ _).trans (mul_le_mul_of_nonneg_left k (quad_self _)))
  rw [mul_pow,mul_pow] at y
  by_contra q
  have h : r^2 < x ⬝ᵥ x := lt_of_not_ge q
  have v := mul_lt_mul_of_pos_left h (lt_of_le_of_lt (sq_nonneg _) h)
  have t := mul_lt_mul_of_pos_left v (pow_pos ha 2)
  linarith only [y,t]

def transform (p : Clean K) (ha : 0 < a) := 1 - (2*a) • R p ha

theorem T_symm : (transform p ha).IsSymm := by
  rw [IsSymm,transform,transpose_sub,transpose_smul,transpose_one,(R_symm p ha).eq]

theorem transform_eq (x : Vec) :
    transform p ha *ᵥ x = x - (2*a) • (R p ha *ᵥ x) := by
  rw [transform,sub_mulVec,one_mulVec,smul_mulVec]

end Prism

end Seven
end Plaquette
