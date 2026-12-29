module

public import Plaquette.ProjectBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Normalize dipole packets using only the unintegrated part of the covariance. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Test
open Height

variable {n : ℕ} {X Y : Label n} {a j k : ℕ} {s h M N : ℝ} {z w : Tagged n}
variable {m l : ℤ} {I J : Flow n} {η ξ : Face n} {p q u v : ℝ}
variable {o : Site n} {b : ℝ} {T : Tagged n → ℂ}


def factor (j : ℕ) (o : Site n) (i : Bool) :=
  Real.exp (bil (stock n j) (central o i) (central o i)/2)

theorem factor_pos (j : ℕ) (o : Site n) (i : Bool) : 0 < factor j o i := Real.exp_pos _

theorem factor_one (j : ℕ) (o : Site n) (i : Bool) : 1 ≤ factor j o i :=
  Real.one_le_exp_iff.mpr (div_nonneg
    (stock_nonneg j (central_size 1 o i).zero_sum) (by norm_num))

theorem factor_le (hr : spanR j ≤ side n) (o : Site n) (i : Bool) :
    factor j o i ≤ Real.exp (2048*(lengthR j)⁻¹^2) := by
  obtain ⟨I,hI,_,hi⟩ := (central_size (lengthR j) o i).test hr
  refine le_trans ?_ hi.pay
  unfold credit factor
  apply Real.exp_le_exp.mpr
  rw [balance_total,hI]
  exact div_le_div_of_nonneg_right (le_add_of_nonneg_left (edge_nonneg _)) (by norm_num)

theorem factor_small (hr : spanR j ≤ side n) (hd : dial j ≤ 1) (o : Site n) (i : Bool) :
    factor j o i ≤ Real.exp 1 := by
  refine (factor_le hr o i).trans (Real.exp_le_exp.mpr ?_)
  have hp := lengthR_pos j
  unfold dial at hd
  have he : (lengthR j)⁻¹ ≤ 1/512 := by
    rw [← one_div]; exact one_div_le_one_div_of_le (by norm_num) ((div_le_one hp).mp hd)
  linarith only [pow_le_pow_left₀ (inv_pos.mpr hp).le he 2]

theorem cook_real {C : Height.Op n} (hc : C.IsSymm) (x : Face n) :
    cook C (0,pack x 0) = (Real.exp (bil C x x/2):ℂ) := by
  change cook C (tag 0 x 0) = _
  rw [cook_eq hc,heat,quadC]
  simp [bil]

theorem factor_cook (j k : ℕ) (o : Site n) (i : Bool) :
    cook (part n j k) (0,basis o i) * (factor k o i:ℂ) = factor j o i := by
  rw [basis,cook_real (part_symm ..),factor,factor,← Complex.ofReal_mul,← Real.exp_add,
    part,stock,stock,bil_diff,bil_diff,bil_diff]
  congr 2; ring

def axis (j : ℕ) (o : Site n) (i : Bool) : Packet n :=
  (factor j o i:ℂ)⁻¹ • pulse (basis o i)

def marginal (j : ℕ) (o : Site n) : Packet n := axis j o false + axis j o true
end Test
end Plaquette
