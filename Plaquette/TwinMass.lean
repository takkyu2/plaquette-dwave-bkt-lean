module

public import Plaquette.TwinSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Both winding numbers in the static response. The common exponential bound is summable even with either quadratic weight. -/
@[expose] public section
noncomputable section
open Finset Filter Topology
namespace Plaquette
namespace Harmonic



open Matrix NormedSpace Flux
set_option synthInstance.maxSize 4096

theorem shell_sum {s : ℝ} (hs : 0 < s) :
    HasSum (fun m : Winding => Real.exp (-s*size m)) (fee s ^ 2) := by
  have hh := sum_shell hs
  have hm := hh.mul hh (summable_mul_of_summable_norm hh.summable.norm hh.summable.norm)
  rw [sq]
  refine ((view false).hasSum_iff.mpr hm).congr_fun fun m => ?_
  simp only [Function.comp_apply,view,Equiv.coe_fn_mk,Bool.not_false,size,← Real.exp_add]
  congr 1
  ring

def square (a : Bool) (m : Winding) := ((m a:ℝ)/2)^2

theorem square_le (a : Bool) (m : Winding) : square a m ≤ Real.exp (size m) := by
  have he := Real.pow_div_factorial_le_exp _ (abs_nonneg (m a:ℝ)) 2
  norm_num [sq_abs,Nat.factorial] at he
  have ht : |(m a:ℝ)| ≤ size m := by
    unfold size
    cases a <;> linarith [abs_nonneg (m true:ℝ),abs_nonneg (m false:ℝ)]
  unfold square
  exact (show ((m a:ℝ)/2)^2 ≤ Real.exp |(m a:ℝ)| by nlinarith [sq_nonneg (m a:ℝ)]).trans
    (Real.exp_le_exp.mpr ht)

theorem price_square {A x : ℝ} {m : Winding} (a : Bool)
    (h : |x| ≤ A * Real.exp (-2*size m)) :
    ‖square a m * x‖ ≤ A * Real.exp (-1*size m) := by
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (by unfold square; positivity : 0 ≤ square a m)]
  refine (mul_le_mul (square_le a m) h (abs_nonneg _) (Real.exp_pos _).le).trans_eq ?_
  rw [mul_left_comm,← Real.exp_add,show size m + -2 * size m = -1*size m by ring]

variable {n : ℕ} {P I E : Type} [Fintype P] [DecidableEq P] [Fintype I] [Fintype E]
  (c : Cell P I E) (k : Option ℕ) (β : ℝ)

theorem joint_response (hk : valid (Mode n P) k) (hβ : 0 < β) (a : Bool) :
    HasSum (fun m => square a m * emptyW c k β n m) (β * stiffness c n k β a) := by
  have hs := (shell_sum (s:=1) (by norm_num)).mul_left (grant (bare c β))
  have hh := Summable.of_norm_bounded hs.summable (fun m =>
    price_square a (empty_tail c k β hk hβ.le m))
  let f := fun m : Winding => square a m * emptyW c k β n m
  change Summable f at hh
  have he (j : ℤ) :
      (∑' m : {m : Winding // m a = j}, f m) = ((j:ℝ)/2)^2 * proportion (n:=n) c k β a j := by
    rw [← reduce_eq c k β hk a j,← tsum_mul_left]
    exact tsum_congr fun m => by simp [f,square,m.property]
  have ht := hh.hasSum.tsum_fiberwise (fun m => m a)
  have hu := ht.congr_fun (fun j => (he j).symm)
  have hv := hu.unique (mass_response c k β hk hβ.ne' a)
  rw [← hv]
  exact hh.hasSum

end Harmonic
end Plaquette
