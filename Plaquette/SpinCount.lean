module

public import Plaquette.HeatGap
public import Plaquette.Actual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity

/-! The cost of charging the excited states in a single eight-mode factor. -/
@[expose] public section
noncomputable section
open Matrix Finset NormedSpace
namespace Plaquette
open scoped Matrix.Norms.L2Operator
namespace Lattice
open Tensor Local


variable {κ : Type} [Fintype κ] [DecidableEq κ]

open Time

theorem orb_size : Fintype.card (Fock Orb) = 256 := by
  rw [Fintype.card_finset]
  norm_num [Orb]

theorem reset_reverse (F : Rep κ) (a : Bool) (i : Fock Orb) :
    reset F (atom a) i * (reset F (atom a) i)ᵀ = F.atSite (unit a a) := by
  rw [reset,← F.tr,← map_mul,transpose_vecMulVec,vecMulVec_mul_vecMulVec]
  simp [unit]

variable (F : Rep κ) {X : Sq κ}

theorem trace_one_line (h : ∀ A, Commute X (F.atSite A)) (a : Bool) :
    256 * (F.atSite (unit a a) * X).trace = X.trace := by
  have hx (i : Fock Orb) :
      (F.atSite (unit a a) * X).trace =
        ((reset F (atom a) i)ᵀ * reset F (atom a) i * X).trace := by
    rw [← reset_reverse F a i,Matrix.mul_assoc,trace_mul_comm,Matrix.mul_assoc,
      (show Commute X (reset F (atom a) i) from h _).eq,← Matrix.mul_assoc]
  have he := sum_congr (s₁ := univ) rfl (fun i _ => hx i)
  rw [sum_const,card_univ,orb_size,nsmul_eq_mul,Nat.cast_ofNat,
    ← Matrix.trace_sum,← Matrix.sum_mul,reset_all F (by simp [atom,norm_state]),one_mul] at he
  exact he

theorem trace_low (h : ∀ A, Commute X (F.atSite A)) :
    256 * (F.P * X).trace = 2*X.trace := by
  rw [Rep.P,both_atoms,map_add,add_mul,trace_add,mul_add,trace_one_line F h,trace_one_line F h]
  ring

theorem heat_complement (t : ℝ) :
    heat F.Q t = F.P + Real.exp (-t) • F.Q := by
  have hq : SemiconjBy F.Q (1 : Sq κ) F.Q := by
    rw [SemiconjBy,mul_one,F.Q_proj.idem]
  have he := heat_through hq t
  rw [heat,Crystal.exp_scalar,Matrix.mul_smul,mul_one] at he
  have hp := heat_kills (H := F.Q) (X := F.P)
    (by rw [Rep.Q,sub_mul,one_mul,F.P_proj.idem,sub_self]) t
  rw [← hp,he,← mul_add,show F.P + F.Q = 1 by unfold Rep.Q; abel,mul_one]

theorem trace_charge (h : ∀ A, Commute X (F.atSite A)) (t : ℝ) :
    (heat F.Q t * X).trace = (2+254*Real.exp (-t))/256 * X.trace := by
  rw [heat_complement,add_mul,Matrix.smul_mul,trace_add,trace_smul,smul_eq_mul,
    Rep.Q,sub_mul,one_mul,trace_sub]
  linarith only [trace_low F h,congrArg (fun a => Real.exp (-t)*a) (trace_low F h)]

end Lattice
end Plaquette
