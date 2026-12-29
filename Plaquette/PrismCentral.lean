module

public import Plaquette.PrismFour
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! All five measuring matrices are symmetric functions of the excited Hamiltonian.
They respect the site, spin and particle-hole actions and the number blocks. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Seven
open Tensor Matrix
namespace Prism

structure FunctionOf (K A : Op Orb) : Prop where
  commute (B : Op Orb) : K * B = B * K → A * B = B * A
  fixed (s : Signed (Fock Orb) (Fock Orb)) : s.push K = K → s.push A = A
  symm : A.IsSymm

namespace FunctionOf
variable {K A B : Op Orb}

theorem one (K : Op Orb) : FunctionOf K 1 where
  commute _ _ := by rw [one_mul,mul_one]
  fixed _ _ := map_one _
  symm := transpose_one

theorem mul (u : FunctionOf K A) (v : FunctionOf K B) : FunctionOf K (A*B) where
  commute C e := by rw [Matrix.mul_assoc,v.commute C e,←Matrix.mul_assoc,u.commute C e,
    Matrix.mul_assoc]
  fixed s e := by rw [map_mul,u.fixed s e,v.fixed s e]
  symm := by
    have g := u.commute K rfl
    rw [IsSymm,transpose_mul,v.symm.eq,u.symm.eq,v.commute A g.symm]

theorem T (u : FunctionOf K A) : FunctionOf K Aᵀ := by rw [u.symm.eq];exact u

theorem R_of (p : Clean K) {a : ℝ} (h : 0 < a) : FunctionOf K (R p h) where
  commute C e := by
    have k : raise K a * C = C * raise K a := by
      rw [raise,mul_add,add_mul,Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one,e]
    calc
      _ = R p h * C * (raise K a * R p h) := by rw [right,mul_one]
      _ = _ := by rw [← Matrix.mul_assoc, Matrix.mul_assoc (R p h) C,
        ← k,← Matrix.mul_assoc (R p h),left,one_mul]
  fixed s e := by
    have k := congrArg s.push (right p h)
    rw [map_mul,raise,map_add,e,map_smul,map_one] at k
    calc
      _ = R p h * (raise K a * s.push (R p h)) := by rw [← Matrix.mul_assoc,left,one_mul]
      _ = _ := by rw [show raise K a * s.push (R p h) = 1 from k,mul_one]
  symm := R_symm p h

theorem T_of (p : Clean K) {a : ℝ} (h : 0 < a) : FunctionOf K (transform p h) where
  commute C e := by
    rw [transform,mul_sub,sub_mul,Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one,
      (R_of p h).commute C e]
  fixed s e := by rw [transform,map_sub,map_one,map_smul,(R_of p h).fixed s e]
  symm := T_symm p h

theorem measure_of (p : Clean K) (i : Fin 5) : FunctionOf K (weight p i) := by
  have l : FunctionOf K p.TA := T_of _ _
  have k : FunctionOf K p.both := (T_of _ _).mul l
  have u : FunctionOf K (leftMap p i) := by
    unfold leftMap
    split
    · exact one _
    · split <;> assumption
  apply u.T.mul
  unfold rightMap
  split
  · exact k
  · split
    · exact R_of _ _
    · exact (R_of _ _).mul l

end FunctionOf

end Prism

end Seven
end Plaquette
