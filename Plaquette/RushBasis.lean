module

public import Plaquette.RushVary
public import Plaquette.RushNear
public import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Compute every entry of the real-time rotation in the spectral basis of the exact exponent. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Charge
open Matrix NormedSpace Filter Topology
open scoped Matrix.Norms.L2Operator ComplexConjugate
variable {ι κ J : Type} [Fintype κ] [DecidableEq κ]
  {A B C D X Y W H : CM κ} {K R a b t u v : ℝ} {s : Bool} {z : ℂ}

open MeasureTheory

abbrev Basis (κ : Type) [DecidableEq κ] [Fintype κ] := CM κ ≃ₐ[ℂ] CM κ

def axes (h : H.IsHermitian) : Basis κ :=
  (Unitary.conjStarAlgAut ℂ _ h.eigenvectorUnitary).symm.toAlgEquiv

theorem on_diag (h : H.IsHermitian) :
    axes h H = diagonal (fun i => (h.eigenvalues i:ℂ)) := by
  apply (axes h).symm.injective
  rw [AlgEquiv.symm_apply_apply]
  have he := h.spectral_theorem
  rw [RCLike.ofReal_eq_complex_ofReal] at he
  exact he

theorem through (U : Basis κ) (A : CM κ) : U (exp A) = exp (U A) :=
  by
    let +nondep : NormedAlgebra ℚ (CM κ) := .restrictScalars ℚ ℂ _
    exact map_exp U U.toLinearMap.continuous_of_finiteDimensional A

theorem exp_diag (f : κ → ℂ) : exp (diagonal f) = diagonal (fun i => Complex.exp (f i)) := by
  rw [Matrix.exp_diagonal]
  congr 1
  funext i
  rw [Complex.exp_eq_exp_ℂ]
  exact (map_exp (Pi.evalRingHom (fun _ : κ => ℂ) i) (continuous_apply i) f)

theorem diagonal_run (h : H.IsHermitian) (t : ℝ) :
    axes h (run H t) =
      diagonal (fun i => Complex.exp (↑t * (Complex.I * h.eigenvalues i))) := by
  rw [run,through,← Complex.coe_smul,map_smul,map_smul,on_diag,← diagonal_smul,
    ← diagonal_smul,exp_diag]
  rfl

def diff (h : H.IsHermitian) (i j : κ) := h.eigenvalues i - h.eigenvalues j

theorem diagonal_act (h : H.IsHermitian) (a t : ℝ) (X : CM κ) (i j : κ) :
    axes h (act H (a*t) X) i j =
      Complex.exp (↑(a * diff h i j) * Complex.I * t) * axes h X i j := by
  rw [act,map_mul,map_mul,diagonal_run,diagonal_run,mul_diagonal,diagonal_mul,
    mul_right_comm,← Complex.exp_add]
  congr 2
  unfold diff
  push_cast
  ring

end Charge
end Plaquette
