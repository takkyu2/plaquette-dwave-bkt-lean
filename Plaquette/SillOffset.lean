module

public import Plaquette.BankPot
public import Plaquette.Actual
public import Plaquette.Threshold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A constant chemical-potential offset cancels on every canonical polydisc. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

open Matrix Tensor NormedSpace Net
namespace Bank
open scoped Matrix.Norms.Operator
variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {n k : ℕ} {P I E : Type} [Fintype P] [DecidableEq P] [Fintype I] [Fintype E]
  {c d : Cell P I E} {a β : ℝ}

theorem constant_exp (A : Sq ι) (u : ℝ) :
    (exp (A + u • 1)).trace = Real.exp u * (exp A).trace := by
  rw [Matrix.exp_add_of_commute A _ ((Commute.one_right _).smul_right u),
    Crystal.exp_scalar,Matrix.mul_smul,mul_one,trace_smul,smul_eq_mul]

theorem Controlled.move {A : Sq ι} {T : Bond n → Sq ι}
    (h : Net.Controlled A T) (u : ℝ) : Net.Controlled (A + u • 1) T := by
  intro x s w b hw ho hb
  have he : untwisted (A+u • 1) T = untwisted A T + u • 1 := by
    unfold untwisted
    rw [add_right_comm]
  rw [he,liftR_add,dbl_add,dbl_real,liftR_one,dbl_one,add_right_comm,constant_exp,constant_exp,
    mul_left_comm _ (Real.exp u)]
  exact mul_le_mul_of_nonneg_left (h hw ho hb) (Real.exp_pos u).le

theorem Offset.normal (h : Offset c d a) (hu : control c n (some k) β) :
    control d n (some k) β := by
  have he : edgeGen d (some k) β (n:=n) = edgeGen c (some k) β :=
    funext fun _ => by simp [edgeGen,transfer,h.2.2.1]
  rw [control,h.local,he]
  exact Controlled.move hu _
end Bank
end Plaquette
