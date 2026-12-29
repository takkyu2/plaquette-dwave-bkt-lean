module

public import Plaquette.RackHolo
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Complexification of a real matrix representation by matrix units. -/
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
variable (F : Sq ι →ₐ[ℝ] Sq κ)

def linear : CM ι →ₗ[ℂ] CM κ where
  toFun X := ∑ i, ∑ j, X i j • tint κ (F (Matrix.single i j 1))
  map_add' := by intros; simp only [Matrix.add_apply,add_smul,sum_add_distrib]
  map_smul' := by
    intros; simp only [Matrix.smul_apply,smul_eq_mul,mul_smul,smul_sum,RingHom.id_apply]

theorem unit (i j : ι) (x : ℂ) :
    linear F (Matrix.single i j x) = x • tint κ (F (Matrix.single i j 1)) := by
  simp [linear,single_apply,ite_and,ite_smul]

theorem products (A B : CM ι) : linear F (A*B) = linear F A * linear F B := by
  rw [matrix_eq_sum_single A,matrix_eq_sum_single B]
  simp only [map_sum,Finset.mul_sum,Finset.sum_mul]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
    sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  rw [unit,unit,Matrix.smul_mul,Matrix.mul_smul,smul_smul,← map_mul,← map_mul]
  by_cases h : l=i
  · subst i; rw [single_mul_single_same,unit,single_mul_single_same,one_mul]
  rw [single_mul_single_of_ne _ _ _ _ h,single_mul_single_of_ne _ _ _ _ h]
  simp

theorem compatible (A : Sq ι) : linear F (tint ι A) = tint κ (F A) := by
  have he (i j : ι) (a : ℝ) :
      tint ι (Matrix.single i j a) = Matrix.single i j (a:ℂ) := by
    ext; simp [tint_agree,single_apply]; split <;> simp_all
  rw [matrix_eq_sum_single A]
  simp only [map_sum,he,unit,Complex.coe_smul,← map_smul,smul_single,smul_eq_mul,mul_one]

def cm : CM ι →ₐ[ℂ] CM κ :=
  AlgHom.ofLinearMap (linear F) (by simpa using compatible F 1) (products F)

theorem cm_tint (A : Sq ι) : cm F (tint ι A) = tint κ (F A) := compatible F A

theorem cm_comm {X : CM κ} (h : ∀ A, Commute (tint κ (F A)) X) (A : CM ι) :
    Commute (cm F A) X := by
  change Commute (∑ i, ∑ j, A i j • tint κ (F (Matrix.single i j 1))) X
  exact Commute.sum_left _ _ _ fun _ _ => Commute.sum_left _ _ _ fun _ _ => (h _).smul_left _

end Lift

end Cellar.Wire
end Plaquette
