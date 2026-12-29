module

public import Plaquette.ChairComplex
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The matrix-unit sum projects to the commutant. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Cellar.Wire
open Matrix NormedSpace Tensor Plaquette.Lattice Crown Filter Topology Local Duo Beads
open scoped Matrix.Norms.L2Operator
variable {V E O J κ : Type} [DecidableEq V] [DecidableEq E] [DecidableEq O] [DecidableEq J]
  [Fintype J] [Fintype κ] [DecidableEq κ]
  {l : Levels} {d U γ β g r a b lam R : ℝ} {M : V → Tag J → Rep κ} {h : Family M}
  {A T : Finset V} {D I : Finset E} {v u : V} {e f : E} {z : E → ℂ} {w : V → ℂ}

variable {ι ρ : Type} [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ]
open Matrix

namespace Lift
variable (F : CM ι →ₐ[ℂ] CM κ)

def sweep (A : CM κ) := ∑ i, ∑ j, F (Matrix.single i j 1) * A * F (Matrix.single j i 1)

theorem sweep_one (A : CM κ) (i j : ι) (c : ℂ) :
    Commute (F (Matrix.single i j c)) (sweep F A) := by
  rw [Commute,SemiconjBy,sweep]
  simp only [Finset.mul_sum,Finset.sum_mul,← Matrix.mul_assoc]
  rw [sum_eq_single_of_mem j (mem_univ _)]
  · symm
    rw [sum_eq_single_of_mem i (mem_univ _)]
    · symm
      refine sum_congr rfl fun k _ => ?_
      rw [← map_mul,single_mul_single_same,Matrix.mul_assoc _ A,
      Matrix.mul_assoc _ (F (Matrix.single k i 1)),← map_mul,single_mul_single_same,
      mul_one,one_mul]
      rw [show Matrix.single i k c = c • Matrix.single i k (1:ℂ) by rw [smul_single,smul_eq_mul,mul_one],
      show Matrix.single k j c = c • Matrix.single k j (1:ℂ) by rw [smul_single,smul_eq_mul,mul_one],
      map_smul,map_smul,Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_assoc]
    intro k _ hk
    refine sum_eq_zero fun m _ => ?_
    rw [Matrix.mul_assoc _ (F (Matrix.single m k 1)),← map_mul,
      single_mul_single_of_ne _ _ _ _ hk,map_zero,mul_zero]
  intro k _ hk
  refine sum_eq_zero fun m _ => ?_
  rw [← map_mul,single_mul_single_of_ne _ _ _ _ (Ne.symm hk),map_zero,zero_mul,zero_mul]

theorem sweep_all (A : CM κ) (B : CM ι) : Commute (F B) (sweep F A) := by
  rw [matrix_eq_sum_single B]
  simp only [map_sum]
  exact Commute.sum_left _ _ _ fun _ _ => Commute.sum_left _ _ _ fun _ _ => sweep_one ..

end Lift

end Cellar.Wire
end Plaquette
