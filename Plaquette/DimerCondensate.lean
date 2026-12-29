module

public import Plaquette.DimerMode
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-! Extensive eigenvalue and pair order for both species at finite volume, including the degenerate ground-state average. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open scoped Plaquette.Seven Matrix.Norms.L2Operator
open Matrix Tensor Plaquette.Lattice
open Mol.Cellar

namespace Dimer
open Crystal Mirror
open Crystal (step)
set_option synthInstance.maxSize 4096
variable {κ : Type} [Fintype κ] [DecidableEq κ] {n d : ℕ}


open Crystal.Light (vol)
open Filter Topology

def uniformMass (μ : Sq (Box n d) →ₗ[ℝ] ℝ) (σ : Option Bool) :=
  μ ((∑ x, observable σ x) * (∑ y, observable σ y)ᵀ)

def Yang (μ : Sq (Box n d) →ₗ[ℝ] ℝ) :=
  ∃ (ev : ℝ) (v : Density.Basis n d → ℝ), 0.00168 * vol n d ≤ ev ∧
    v ⬝ᵥ v = 1 ∧ pairDensity μ Density.createTwo *ᵥ v = ev • v

def Ordered (μ : Sq (Box n d) →ₗ[ℝ] ℝ) :=
  (∀ σ : Option Bool, 0.000105 * vol n d ^ 2 ≤ uniformMass μ σ) ∧ Yang μ

namespace Solid
variable (S : Solid n) {g β : ℝ} (he : Even d) (hl : 10^24 ≤ d)
    (hg : 0 < g) (hi : g ≤ 1/10^1000)
include he hl hg hi

theorem condensed (hb : 0 < β) (hc : Light.Aurora.start n d ≤ β*g^2) :
    Ordered (Time.state (S.physical d g) β) := by
  have hd : 0 < d := by omega
  have hh := S.average_condensation he hl hg hi hb hc
  constructor
  · intro σ
    rw [uniformMass,← total_square]
    cases σ with
    | none => exact hh
    | some i => exact hh.trans (S.averaged_le hd g β i)
  rw [total_square] at hh
  exact Density.large (Time.law (S.physical_sym hd g) β) hh

theorem ground_condensed :
    Ordered (Time.bottom (S.physical_sym (by omega : 0 < d) g)) := by
  have hd : 0 < d := by omega
  have ho (σ : Option Bool) :
      0.000105 * vol n d ^ 2 ≤ uniformMass (Time.bottom (S.physical_sym hd g)) σ := by
    apply ge_of_tendsto (Time.zero_temperature (S.physical_sym hd g)
      ((∑ x, observable σ x) * (∑ y, observable σ y)ᵀ))
    filter_upwards [eventually_gt_atTop (0:ℝ),eventually_ge_atTop (Light.Aurora.start n d/g^2)] with β hb hc
    exact (S.condensed he hl hg hi hb ((div_le_iff₀ (sq_pos_of_pos hg)).mp hc)).1 σ
  exact ⟨ho,Density.large (Time.bottom_law _) (ho none)⟩

end Solid

end Dimer
end Mol
end Plaquette
