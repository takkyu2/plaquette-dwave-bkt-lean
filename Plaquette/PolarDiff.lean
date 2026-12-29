module

public import Plaquette.Calibration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Telescoping through neighbouring weights replaces the need to assume an irreducible-spin multiplicity formula. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Crown
open Filter Topology
variable {t w v u x y r q n γ : ℝ}

open Matrix NormedSpace Tensor
open scoped Matrix.Norms.L2Operator
variable {κ : Type} [Fintype κ] [DecidableEq κ]
  {A C R S Z P Q X Y : Sq κ} {f : Sq κ →ₗ[ℝ] ℝ}

def difference (P Q : Sq κ) : Sq κ →ₗ[ℝ] ℝ where
  toFun X := (P*X).trace - (Q*X).trace
  map_add' A B := by simp only [mul_add,trace_add];ring
  map_smul' r A := by simp [mul_sub]

theorem climb (hC : Commute R C) (hs : P*R = R*Q)
    (hp : P*C = P*R*A + x • P) (hq : Q*C = Q*A*R + x • Q) :
    Cal (difference P Q) R C x := by
  refine ⟨hC,fun X hx => ?_⟩
  have he : (P*R*A*X).trace = (Q*A*R*X).trace := by
    rw [hs,Matrix.mul_assoc R,Matrix.mul_assoc R,trace_mul_comm R,Matrix.mul_assoc (Q*A),← hx.eq,← Matrix.mul_assoc (Q*A)]
  simp only [difference,LinearMap.coe_mk,AddHom.coe_mk]
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc Q,hp,hq,add_mul,add_mul,Matrix.smul_mul,
    Matrix.smul_mul,trace_add,trace_add,he,trace_smul,trace_smul,smul_eq_mul,smul_eq_mul]
  ring

theorem climb_exp (hC : Commute R C) (hs : P*R = R*Q)
    (hp : P*C = P*R*A + x • P) (hq : Q*C = Q*A*R + x • Q) (n t w : ℝ) :
    (P*exp (zone n t w C)).trace - (Q*exp (zone n t w C)).trace =
      Real.exp (radial n t w x)*(P.trace-Q.trace) := by
  simpa only [difference,LinearMap.coe_mk,AddHom.coe_mk,mul_one] using
    (climb hC hs hp hq).zone_eq n t w

end Crown
end Plaquette
