module

public import Plaquette.ProbeCalc
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Spectral representation of the two-point function and its
right derivative at zero, with no assumptions on the level spacing. -/
@[expose] public section
noncomputable section
open Matrix Finset NormedSpace
namespace Plaquette
open scoped Matrix.Norms.L2Operator
namespace Lattice
open Tensor Local


variable {κ : Type} [Fintype κ] [DecidableEq κ]

namespace Time


def heat (H : Sq κ) (t : ℝ) := exp ((-t) • H)
def partition (H : Sq κ) (β : ℝ) := (heat H β).trace
def pair (H : Sq κ) (β t : ℝ) (A B : Sq κ) :=
  (heat H (β-t) * A * heat H t * B).trace / partition H β
def state (H : Sq κ) (β : ℝ) := Gibbs.avg ((-β) • H)

variable {H : Sq κ} (h : H.IsSymm)

theorem heat_tr (t : ℝ) : (heat H t)ᵀ = heat Hᵀ t := by
  rw [heat,heat,← Matrix.exp_transpose,transpose_smul]

theorem heat_add (H : Sq κ) (s t : ℝ) : heat H (s+t) = heat H s * heat H t := by
  rw [heat,heat,heat,neg_add,add_smul]
  exact Matrix.exp_add_of_commute _ _ (((Commute.refl H).smul_left _).smul_right _)

theorem heat_zero (H : Sq κ) : heat H 0 = 1 := by rw [heat,neg_zero,zero_smul,exp_zero]

theorem pair_zero (H : Sq κ) (β : ℝ) (A B : Sq κ) :
    pair H β 0 A B = state H β (A*B) := by
  rw [pair,sub_zero,heat_zero,mul_one,Matrix.mul_assoc]
  rfl

theorem fourier_heat (t : ℝ) :
    fourier h (heat H t) = diagonal (fun i => Real.exp (-t * level h i)) := by
  let u : (Sq κ)ˣ := ⟨(Q h)ᵀ,Q h,unitL h,unitR h⟩
  have he (A : Sq κ) : fourier h A = ↑u * A * ↑u⁻¹ := by
    rw [fourier,act,transpose_transpose]
    rfl
  have hs : fourier h ((-t) • H) = (-t) • fourier h H := by
    simp only [fourier,act,Matrix.mul_smul,Matrix.smul_mul]
  rw [heat,he,← Matrix.exp_units_conj,← he,hs,fourier_base,← diagonal_smul,Matrix.exp_diagonal]
  congr 1
  funext i
  rw [Real.exp_eq_exp_ℝ]
  exact map_exp (Pi.evalRingHom (fun _ : κ => ℝ) i) (continuous_apply i) _

include h in
theorem positive [Nonempty κ] (β : ℝ) : 0 < partition H β :=
  exp_trace_pos (h.smul _)

include h in
theorem law [Nonempty κ] (β : ℝ) : Law (state H β) := gibbs_law (h.smul _)

theorem pair_modes (β t : ℝ) (A B : Sq κ) :
    pair H β t A B =
      (∑ i, ∑ j, Real.exp (-(β-t)*level h i) * Real.exp (-t*level h j) *
        fourier h A i j * fourier h B j i) / partition H β := by
  rw [pair,← trace_fourier h,fourier_mul,fourier_mul,fourier_mul,fourier_heat,fourier_heat]
  simp only [trace,diag_apply,Matrix.mul_apply (N := fourier h B),mul_diagonal,diagonal_mul]
  congr 1
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem state_modes (β : ℝ) (A : Sq κ) :
    state H β A =
      (∑ i, Real.exp (-β*level h i) * fourier h A i i) / partition H β := by
  change (heat H β * A).trace / partition H β = _
  rw [← trace_fourier h,fourier_mul,fourier_heat]
  simp only [trace,diag_apply,diagonal_mul]

end Time

end Lattice
end Plaquette
