module

public import Plaquette.ChairComplex
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A contraction identity for left and right multiplication. -/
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

def pull (κ : Type) [Fintype κ] [DecidableEq κ] : (CM κ → CM κ) →ₗ[ℂ] CM κ where
  toFun T := ∑ i, ∑ j, T (Matrix.single i j 1) * Matrix.single j i 1
  map_add' := by intros; simp only [Pi.add_apply,add_mul,sum_add_distrib]
  map_smul' := by intros; simp only [Pi.smul_apply,Matrix.smul_mul,smul_sum,RingHom.id_apply]

theorem pull_one (A : CM κ) (i j : κ) :
    Matrix.single i j 1 * A * Matrix.single j i 1 = A j j • Matrix.single i i 1 := by
  ext x y
  by_cases hy : y = i
  · subst y
    rw [mul_single_apply_same,mul_one]
    by_cases hx : x = i
    · subst x; rw [single_mul_apply_same]; simp
    rw [single_mul_apply_of_ne _ _ _ _ _ hx]
    simp [Ne.symm hx]
  rw [mul_single_apply_of_ne _ _ _ _ _ hy]
  simp [Ne.symm hy]

theorem pull_mix (A B : CM κ) :
    pull κ (fun Y => A*Y*B) = B.trace • A := by
  change ∑ i, ∑ j, A*Matrix.single i j 1*B*Matrix.single j i 1 = _
  have he (i j : κ) : A*Matrix.single i j 1*B*Matrix.single j i 1 =
      A*(B j j • Matrix.single i i 1) := by
    rw [← pull_one,Matrix.mul_assoc A,Matrix.mul_assoc A]
  simp only [he,
    Matrix.mul_smul,← sum_smul,← smul_sum,← Finset.mul_sum,sum_single_one,mul_one]
  rfl

end Lift

end Cellar.Wire
end Plaquette
