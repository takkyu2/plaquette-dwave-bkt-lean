module

public import Plaquette.ClSteps
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! Intertwining exponentials on opposite sides of a bilinear pairing. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Surface
open Matrix Tensor Mirror Filter Topology NormedSpace
open scoped Kronecker Matrix.Norms.Operator
namespace Tide
set_option synthInstance.maxSize 4096

variable {I J κ α γ : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype κ] [DecidableEq κ]


variable {U V : Type} [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U] [Nontrivial U]
    [FiniteDimensional ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem exp_pass (A B : U →L[ℝ] U) (G : U →ₗ[ℝ] U →ₗ[ℝ] V)
    (he : ∀ x y, G (A x) y = G x (B y)) (x y : U) :
    G (integrate A x) y = G x (integrate B y) := by
  have hh (r : ℝ) (n : ℕ) (x y : U) :
      G ((approx A 0 r ^ n) x) y = G x ((approx B 0 r ^ n) y) := by
    induction n generalizing x with
    | zero => simp
    | succ n ih =>
      rw [pow_succ,pow_succ',mul_apply_eq_comp,mul_apply_eq_comp,ih]
      simp [approx,he]
  have hx := ((G.flip y).continuous_of_finiteDimensional.tendsto _).comp
    (step_limit A 0 (x:=fun _ => x) tendsto_const_nhds)
  have hy := ((G x).continuous_of_finiteDimensional.tendsto _).comp
    (step_limit B 0 (x:=fun _ => y) tendsto_const_nhds)
  simp only [Function.comp_def,LinearMap.flip_apply,hh] at hx hy
  exact tendsto_nhds_unique hx hy

end Tide
end Surface
end Plaquette
