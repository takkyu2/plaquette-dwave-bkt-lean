module

public import Plaquette.PolarGroup
public import Plaquette.Laws
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Functional calculus at a scalar value of a Casimir under a trace difference. Only cyclicity and a commuting test are needed. -/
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

structure Cal (f : Sq κ →ₗ[ℝ] ℝ) (Q A : Sq κ) (x : ℝ) : Prop where
  comm : Commute Q A
  test : ∀ X, Commute Q X → f (A*X) = x*f X

theorem trivial_cal (f : Sq κ →ₗ[ℝ] ℝ) (Q : Sq κ) : Cal f Q 1 1 :=
  ⟨Commute.one_right _,fun X _ => by simp⟩

namespace Cal
omit [DecidableEq κ] in
theorem mul (ha : Cal f Q A x) (hb : Cal f Q C y) : Cal f Q (A*C) (x*y) := by
  refine ⟨ha.comm.mul_right hb.comm,fun X h => ?_⟩
  rw [Matrix.mul_assoc,ha.test _ (hb.comm.mul_right h),hb.test _ h,mul_assoc]

theorem smul (ha : Cal f Q A x) (y : ℝ) : Cal f Q (y • A) (y*x) := by
  refine ⟨ha.comm.smul_right _,fun X h => ?_⟩
  rw [Matrix.smul_mul,map_smul,smul_eq_mul,ha.test _ h,mul_assoc]

theorem add (ha : Cal f Q A x) (hb : Cal f Q C y) : Cal f Q (A+C) (x+y) := by
  refine ⟨ha.comm.add_right hb.comm,fun X h => ?_⟩
  rw [add_mul,map_add,ha.test _ h,hb.test _ h,add_mul]

omit [DecidableEq κ] in
theorem sub (ha : Cal f Q A x) (hb : Cal f Q C y) : Cal f Q (A-C) (x-y) := by
  refine ⟨ha.comm.sub_right hb.comm,fun X h => ?_⟩
  rw [sub_mul,map_sub,ha.test _ h,hb.test _ h,sub_mul]

theorem pow (ha : Cal f Q A x) (k : ℕ) : Cal f Q (A^k) (x^k) := by
  induction k with
  | zero => simp only [pow_zero];exact trivial_cal ..
  | succ k ih => rw [pow_succ,pow_succ];exact ih.mul ha

theorem eq (ha : Cal f Q A x) : f A = x*f 1 := by simpa using ha.test 1 (Commute.one_right _)

theorem eval (ha : Cal f Q A x) : f (exp A) = Real.exp x * f 1 := by
  have h := (expSeries_hasSum_exp (𝕂:=ℝ) A).mapL f.toContinuousLinearMap
  have h' := (expSeries_hasSum_exp (𝕂:=ℝ) x).mul_right (f 1)
  rw [Real.exp_eq_exp_ℝ]
  apply HasSum.unique h
  refine h'.congr_fun fun k => ?_
  simp only [expSeries_apply_eq,map_smul,smul_eq_mul,mul_assoc]
  exact congrArg ((k.factorial:ℝ)⁻¹ * ·) (ha.pow k).eq

end Cal

def defect (n w : ℝ) (C : Sq κ) := (n^2)⁻¹ • C - (w^2) • (1:Sq κ)
def zone (n t w : ℝ) (C : Sq κ) := (t/(2*n)) • C + (n/4) • (defect n w C)^2

theorem Cal.zone_eq (hc : Cal f Q C x) (n t w : ℝ) :
    f (exp (zone n t w C)) = Real.exp (radial n t w x) * f 1 := by
  have hz := (hc.smul (t/(2*n))).add
    ((((hc.smul (n^2)⁻¹).sub ((trivial_cal f Q).smul (w^2))).pow 2).smul (n/4))
  rw [mul_one,inv_mul_eq_div] at hz
  exact hz.eval

end Crown
end Plaquette
