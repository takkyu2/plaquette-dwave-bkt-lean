module

public import Plaquette.RushChain
public import Plaquette.RushLoad
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The rate of a whole collection of translates uses the maximum absolute coefficient. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Charge
open Matrix NormedSpace Filter Topology
open scoped Matrix.Norms.L2Operator ComplexConjugate
variable {ι κ J : Type} [Fintype κ] [DecidableEq κ]
  {A B C D X Y W H : CM κ} {K R a b t u v : ℝ} {s : Bool} {z : ℂ}

variable [Fintype ι] [Fintype J] {E : J → CM κ} {X₀ Y₀ : ι → CM κ} {p q r : Bool}

omit [DecidableEq κ] in
theorem bracket_scaled (z : ι → ℂ) (A : ι → CM κ) (X : CM κ) :
    bracket (∑ i, z i • A i) X = ∑ i, z i • kick false (A i) X := by
  simp only [bracket,even_kick,Finset.sum_mul,Finset.mul_sum,
    Matrix.smul_mul,Matrix.mul_smul,smul_sub,Finset.sum_sub_distrib]

omit [Fintype ι] [DecidableEq κ] in
theorem kick_sum_first (s : Bool) (S : Finset ι) (f : ι → CM κ) (X : CM κ) :
    kick s (∑ i ∈ S, f i) X = ∑ i ∈ S, kick s (f i) X := by
  cases s <;> simp only [even_kick,odd_kick,Finset.sum_mul,Finset.mul_sum,
    Finset.sum_add_distrib,Finset.sum_sub_distrib]

theorem Chain.priced (h : Chain E false X₀ a) (hk : 0 ≤ K) {z : ι → ℂ}
    (hz : ∀ i, ‖z i‖ ≤ K) :
    Load E (∑ i, z i • X₀ i) (K*(a+a^2)) := by
  have ha := h.nn
  refine ⟨by positivity,fun j => ?_,fun s Y => ?_⟩
  · rw [bracket_scaled]
    refine (norm_sum_le ..).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ((h.col j).trans
      (le_add_of_nonneg_right (sq_nonneg a))) hk)
    rw [Finset.mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hz i) (norm_nonneg _)
  have hu := mul_le_mul_of_nonneg_left ((h.second s Y).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left ha) (var_nn ..))) hk
  rw [← mul_assoc] at hu
  refine le_trans ?_ hu
  simp only [variation,bracket_scaled,kick_sum_first,kick_scale]
  rw [sum_comm (f:=fun i j => pairCost false s (X₀ i) (E j) Y),Finset.mul_sum]
  refine sum_le_sum fun j _ => (norm_sum_le ..).trans ?_
  rw [Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [norm_smul]
  simp only [pairCost,err,Bool.not_false,Bool.true_and]
  exact mul_le_mul_of_nonneg_right (hz i) (norm_nonneg _)

end Charge
end Plaquette
