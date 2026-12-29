module

public import Plaquette.Net
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Exact edge identities for the local rotation, including the sign
of the second-order diagonal contribution. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
open scoped Matrix.Norms.L2Operator
namespace Lattice
open Tensor Local


namespace Net
variable {κ I E : Type} [Fintype κ] [DecidableEq κ] [DecidableEq I]
    [Fintype E] (G : Net κ I E)


variable (e : E)

theorem AX : G.A e * G.X e = G.T e * G.P e := by
  rw [A,X,T,P,Matrix.mul_smul,Matrix.smul_mul,mixer_eq _ _ (G.apart e)]

theorem XA : G.X e * G.A e = 0 := by
  rw [A,X,Matrix.smul_mul,mixer_H _ _ (G.apart e),smul_zero]

theorem XP : G.X e * G.P e = G.X e := by
  rw [X,P,Matrix.smul_mul,mixer_bed _ _ (G.apart e)]

theorem PX : G.P e * G.X e = 0 := by
  rw [X,P,Matrix.mul_smul,mixer_vanish _ _ (G.apart e),smul_zero]

theorem PTP : G.P e * G.T e * G.P e = 0 := by
  rw [T,P,Matrix.mul_smul,Matrix.smul_mul,bed_beam _ _ (G.apart e),smul_zero]

theorem PTX : G.P e * G.T e * G.X e = G.W e := by
  rw [T,X,W,P,Matrix.mul_smul,Matrix.mul_smul,Matrix.smul_mul,smul_smul,G.sign_sq,
    one_smul,mixer_reward _ _ (G.apart e)]

theorem S_skew : (G.S e)ᵀ = -G.S e := by rw [S,transpose_sub,transpose_transpose,neg_sub]

theorem rotation_skew : G.rotationᵀ = -G.rotation := by
  simp only [rotation,transpose_sum,S_skew,sum_neg_distrib]

theorem O_sym : (G.O e).IsSymm := by
  rw [IsSymm,O,transpose_add,transpose_mul,transpose_mul,(G.T_sym e).eq,
    (G.P_proj e).symm.eq,add_comm]

theorem Y_sym : (G.Y e).IsSymm := (G.T_sym e).sub ((G.O_sym e).smul _)
theorem R_sym : (G.R e).IsSymm := (G.T_sym e).sub (G.O_sym e)

theorem S_eq : lie (G.S e) (G.A e) = -G.O e := by
  have ha := congrArg Matrix.transpose (G.AX e)
  rw [transpose_mul,transpose_mul,(G.A_sym e).eq,(G.T_sym e).eq,(G.P_proj e).symm.eq] at ha
  have hb := congrArg Matrix.transpose (G.XA e)
  rw [transpose_mul,(G.A_sym e).eq,transpose_zero] at hb
  rw [lie,S,Matrix.mul_sub,Matrix.sub_mul,G.XA,ha,G.AX,hb,O]
  abel

theorem RP : G.R e * G.P e = 0 := by
  rw [R,O,Matrix.sub_mul,Matrix.add_mul,G.PTP,add_zero,Matrix.mul_assoc,(G.P_proj e).idem,sub_self]

theorem PR : G.P e * G.R e = 0 := by
  have he := congrArg Matrix.transpose (G.RP e)
  rwa [transpose_mul,(G.P_proj e).symm.eq,(G.R_sym e).eq,transpose_zero] at he

theorem RQ : (1-G.P e) * G.R e * (1-G.P e) = G.R e := by
  rw [sub_mul,G.PR,sub_zero,one_mul,mul_sub,G.RP,mul_one,sub_zero]

theorem SP : G.S e * G.P e = G.X e := by
  have he := congrArg Matrix.transpose (G.PX e)
  rw [transpose_mul,(G.P_proj e).symm.eq,transpose_zero] at he
  rw [S,sub_mul,G.XP,he,sub_zero]

theorem YP : G.Y e * G.P e = (1/2:ℝ) • (G.T e * G.P e) := by
  rw [Y,O,sub_mul,Matrix.smul_mul,add_mul,G.PTP,add_zero,Matrix.mul_assoc,(G.P_proj e).idem]
  nth_rw 1 [← one_smul ℝ (G.T e * G.P e)]
  rw [← sub_smul,show (1:ℝ)-1/2=1/2 by norm_num]

theorem PYS : G.P e * G.Y e * G.S e * G.P e = (1/2:ℝ) • G.W e := by
  have he := congrArg Matrix.transpose (G.YP e)
  rw [transpose_mul,transpose_smul,transpose_mul,(G.T_sym e).eq,(G.P_proj e).symm.eq,
    (G.Y_sym e).eq] at he
  rw [Matrix.mul_assoc,G.SP,he,Matrix.smul_mul,G.PTX]

theorem PST : G.P e * lie (G.S e) (G.Y e) * G.P e = -G.W e := by
  have he := congrArg Matrix.transpose (G.PYS e)
  rw [transpose_mul,transpose_mul,transpose_mul,transpose_smul,G.S_skew,(G.P_proj e).symm.eq,
    (G.Y_sym e).eq,(G.W_sym e).eq,neg_mul,mul_neg,← Matrix.mul_assoc,← Matrix.mul_assoc,
    neg_eq_iff_eq_neg] at he
  rw [lie,mul_sub,sub_mul,← Matrix.mul_assoc (G.P e),← Matrix.mul_assoc (G.P e) (G.Y e),he,
    G.PYS,sub_eq_add_neg,← neg_add,← add_smul,show (1:ℝ)/2+1/2=1 by norm_num,one_smul]

end Net
end Lattice
end Plaquette
