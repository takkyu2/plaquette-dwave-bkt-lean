module

public import Plaquette.StockMode
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Heat sends each normalized axis to its successor plus a scalar, with no loss in the coefficient. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Test
open Height

variable {n : ℕ} {X Y : Label n} {a j k : ℕ} {s h M N : ℝ} {z w : Tagged n}
variable {m l : ℤ} {I J : Flow n} {η ξ : Face n} {p q u v : ℝ}
variable {o : Site n} {b : ℝ} {T : Tagged n → ℂ}


theorem without_add (P Q : Packet n) : withoutOne (P+Q) = withoutOne P + withoutOne Q := by
  rw [withoutOne,withoutOne,withoutOne,fixed,fixed,fixed,act_add,add_smul,add_sub_add_comm]

theorem without_smul (c : ℂ) (P : Packet n) :
    withoutOne (c • P) = c • withoutOne P := by
  rw [withoutOne,withoutOne,fixed,fixed,act_smul,mul_smul,smul_sub]

theorem without_sub (P Q : Packet n) : withoutOne (P-Q) = withoutOne P - withoutOne Q := by
  rw [sub_eq_add_neg,← neg_one_smul ℂ Q,without_add,without_smul,neg_one_smul,sub_eq_add_neg]

theorem without_one (n : ℕ) : withoutOne (1:Packet n) = 0 := by
  rw [withoutOne,fixed,act_unit,show clear (0:Tagged n) = 1 from ite_eq_left rfl,one_smul,sub_self]

theorem without_pulse (U : Z n) : withoutOne (pulse U) = pulse U := by
  rw [withoutOne,pulse_fixed,zero_smul,sub_zero]

theorem pulse_shift (C : Height.Op n) (U : Z n) :
    evolve C (pulse U) = cook C (0,U) • (pulse U + 1) - 1 := by
  have he := cook_even C (0,U)
  rw [Prod.neg_mk,neg_zero] at he
  rw [pulse,map_sub,evolve_one,map_smul,map_add,evolve_unit,evolve_unit,he,sub_add_cancel,
    ← smul_add,smul_comm]

theorem pulse_no_scalar (C : Height.Op n) (U : Z n) :
    withoutOne (evolve C (pulse U)) = cook C (0,U) • pulse U := by
  rw [pulse_shift,without_sub,without_smul,without_add,without_one,without_pulse,add_zero,sub_zero]

theorem axis_shift (j k : ℕ) (o : Site n) (i : Bool) :
    withoutOne (evolve (part n j k) (axis j o i)) = axis k o i := by
  have hj : (factor j o i:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (factor_pos ..).ne'
  have hk : (factor k o i:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (factor_pos ..).ne'
  rw [axis,map_smul,without_smul,pulse_no_scalar,smul_smul,axis]
  congr 1
  field_simp
  simpa only [mul_comm] using factor_cook j k o i

theorem marginal_shift (j k : ℕ) (o : Site n) :
    withoutOne (evolve (part n j k) (marginal j o)) = marginal k o := by
  rw [marginal,map_add,without_add,axis_shift,axis_shift,marginal]

theorem marginal_on (j : ℕ) (o : Site n) : On {o} 3 (marginal j o) :=
  ((mode_basis o false).inside.scale _).add ((mode_basis o true).inside.scale _)
theorem marginal_bal (j : ℕ) (o : Site n) : Balanced (marginal j o) :=
  ((pulse_bal _).scale _).add ((pulse_bal _).scale _)

theorem axis_le (s : ℝ) (hh : 0 ≤ h) (hu : h ≤ 1)
    (hr : spanR j ≤ side n) (hd : dial j ≤ 1) (o : Site n) (i : Bool) :
    Bound s h j {o} (axis j o i) (12*Real.exp 1*dial j^2) := by
  have hp := factor_pos j o i
  refine (((mode_basis o i).cost hh hu hr hd (mem_singleton_self o) s).scale _).mono ?_
  rw [norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
  exact mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ (factor_one ..))

theorem marginal_le (s : ℝ) (hh : 0 ≤ h) (hu : h ≤ 1)
    (hr : spanR j ≤ side n) (hd : dial j ≤ 1) (o : Site n) :
    Bound s h j {o} (marginal j o) (24*Real.exp 1*dial j^2) :=
  ((axis_le s hh hu hr hd o _).add (axis_le s hh hu hr hd o _)).mono (by linarith)
end Test
end Plaquette
