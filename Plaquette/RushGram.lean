module

public import Plaquette.RushMove
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Hilbert–Schmidt trace inequalities for a middle insertion bounded in operator norm. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Charge
open Matrix NormedSpace Filter Topology
open scoped Matrix.Norms.L2Operator ComplexConjugate
variable {ι κ J : Type} [Fintype κ] [DecidableEq κ]
  {A B C D X Y W H : CM κ} {K R a b t u v : ℝ} {s : Bool} {z : ℂ}

def hs (X : CM κ) := ∑ j, ∑ i, ‖X i j‖^2

omit [DecidableEq κ] in
theorem hs_nn (X : CM κ) : 0 ≤ hs X := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

omit [DecidableEq κ] in
theorem hs_trace (X : CM κ) : (Xᴴ * X).trace = (↑(hs X):ℂ) := by
  simp only [trace,diag_apply,Matrix.mul_apply,conjTranspose_apply,hs,Complex.ofReal_sum]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  rw [mul_comm,← Complex.normSq_eq_norm_sq]
  exact Complex.mul_conj _

omit [DecidableEq κ] in
theorem hs_norm (X : CM κ) : ‖(Xᴴ * X).trace‖ = hs X := by
  rw [hs_trace,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hs_nn _)]

omit [DecidableEq κ] in
theorem hs_star (X : CM κ) : hs Xᴴ = hs X := by
  rw [← hs_norm,conjTranspose_conjTranspose,trace_mul_comm,hs_norm]

theorem hs_mul (X Y : CM κ) : hs (X*Y) ≤ ‖X‖^2 * hs Y := by
  rw [hs,hs,Finset.mul_sum]
  refine sum_le_sum fun j _ => ?_
  let c := (EuclideanSpace.equiv κ ℂ).symm (fun i => Y i j)
  have he := pow_le_pow_left₀ (norm_nonneg _) (Matrix.l2_opNorm_mulVec X c) 2
  rw [mul_pow,EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq] at he
  exact he

omit [DecidableEq κ] in
theorem square_trace (X Y : CM κ) :
    ‖(X*Y).trace‖^2 ≤ hs X * hs Y := by
  let f (p : κ × κ) := ‖X p.2 p.1‖
  let g (p : κ × κ) := ‖Y p.1 p.2‖
  have he : ‖(X*Y).trace‖ ≤ ∑ i, f i * g i := by
    rw [Fintype.sum_prod_type,trace]
    have ht := norm_sum_le (univ : Finset κ) (fun i => (X*Y) i i)
    rw [sum_comm (f:=fun i j => f (i,j)*g (i,j))]
    refine ht.trans (sum_le_sum fun i _ => ?_)
    rw [Matrix.mul_apply]
    exact (norm_sum_le ..).trans_eq (sum_congr rfl fun j _ => norm_mul ..)
  refine (pow_le_pow_left₀ (norm_nonneg _) he 2).trans ((sum_mul_sq_le_sq_mul_sq univ f g).trans_eq ?_)
  simp only [Fintype.sum_prod_type,f,g,hs]
  exact congrArg (_*·) (sum_comm)

end Charge
end Plaquette
