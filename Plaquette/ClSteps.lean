module

public import Plaquette.ProductLimit
public import Plaquette.Port
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity

/-! Product limits for finite-dimensional marked evolutions. A quadratic term per step does not affect the limit. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Surface
open Tensor Mirror
open scoped Kronecker Matrix.Norms.Operator
open NormedSpace Filter Topology


variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [Nontrivial X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [Nontrivial Y]

def integrate (A : X →L[ℝ] X) (x : X) := exp A x

def approx (A B : X →L[ℝ] X) (r : ℝ) := 1 + r • A + r^2 • B

theorem approx_limit (A B : X →L[ℝ] X) :
    Tendsto (fun n => (approx A B (dt n))^n) atTop (𝓝 (exp A)) := by
  let +nondep : NormedAlgebra ℚ (X →L[ℝ] X) := .restrictScalars ℚ ℝ _
  apply product_limit
  · have h := hasDerivAt_id' (0:ℝ)
    unfold approx
    simpa [sq] using! (((h.smul_const A).const_add 1).add ((h.mul h).smul_const B))
  · simp [approx]

theorem step_limit (A B : X →L[ℝ] X) {x : ℕ → X} {z : X} (h : Tendsto x atTop (𝓝 z)) :
    Tendsto (fun n => (approx A B (dt n)^n) (x n)) atTop (𝓝 (integrate A z)) := by
  have hc : Continuous (fun p : (X →L[ℝ] X) × X => p.1 p.2) := continuous_fst.clm_apply continuous_snd
  exact (hc.tendsto _).comp ((approx_limit A B).prodMk_nhds h)

theorem exp_range (A : X →L[ℝ] X) (B : Y →L[ℝ] Y) (F : X →ₗ[ℝ] Y)
    (hc : Continuous F) (h : ∀ x, F (A x) = B (F x)) (x : X) :
    F (integrate A x) = integrate B (F x) := by
  have he (r : ℝ) (n : ℕ) :
      F ((approx A 0 r ^ n) x) = (approx B 0 r ^ n) (F x) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',pow_succ']
      simp [approx,h] at ih ⊢
      rw [ih]
  have hx := (hc.tendsto _).comp (step_limit A 0 (x := fun _ => x) tendsto_const_nhds)
  simp only [Function.comp_def,he] at hx
  exact tendsto_nhds_unique hx (step_limit B 0 (x := fun _ => F x) tendsto_const_nhds)

end Surface
end Plaquette
