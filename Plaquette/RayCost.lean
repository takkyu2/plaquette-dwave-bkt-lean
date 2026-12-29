module

public import Plaquette.SeamRay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity

/-! All three commutator costs are governed by the original infrared coefficient. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Surface
open Tensor Mirror
open scoped Kronecker Matrix.Norms.Operator
open NormedSpace Filter Topology


open Plaquette.Lattice
variable {d : ℕ} {W P E : Type} [Fintype W] [DecidableEq W]
  [Fintype P] [Fintype E] {α : Type}
set_option synthInstance.maxSize 4096


namespace Phase


variable {N n M : ℕ} {U : Type} [Fintype U] [DecidableEq U]
    (σ : U → Fin M → Local.Orb → W)


omit [DecidableEq U] in
theorem seam_mass (b : Bool) (w : U → ℝ) :
    (∑ j : Bool × U, seamWeight b w j ^ 2) = ∑ j, w j ^ 2 := by
  cases b <;> simp [Fintype.sum_prod_type,seamWeight]

omit [DecidableEq U] in
theorem ray_price (b : Bool) (w : U → ℝ) {g : ℝ} (hg : 0 < g)
    (hM : 0 < M) (hN : 0 < N) :
    (∑ i : Entry U M N, coeff w b i ^ 2 * (2/(80*g))^2) = chi M N g * (∑ j, w j ^ 2) := by
  have he (i : Entry U M N) : coeff w b i ^ 2 * (2/(80*g))^2 =
      weigh (seamWeight b w) i ^ 2 * (2/(80*g))^2 / gain M N ^2 := by
    rw [coeff,div_pow,div_mul_eq_mul_div]
  simp only [he,← Finset.sum_div,seam_norm,seam_mass]
  have hs := strength_pos
  unfold chi gain
  field_simp
  ring

theorem ray_charges (h : distinctSites σ) {g u : ℝ} (hg : 0 < g) (hM : 0 < M) (hN : 0 < N)
    (hn : 0 < n) {w : U → ℝ} (hw : chi M N g * (∑ j, w j ^ 2) ≤ 0.000011*u^2) :
    Charges (ray σ g N n w false) (ray σ g N n w true) u := by
  refine charges (wire_signals σ h hg N) hn ?_ ((ray_price false w hg hM hN).le.trans hw)
    ((ray_price true w hg hM hN).le.trans hw)
  intro i
  cases he : i.1.1 <;> simp [coeff,weigh,seamWeight,he]

end Phase

end Surface
end Plaquette
