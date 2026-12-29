module

public import Plaquette.RingStatement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! Equation of state and equivalence at a fixed molecular density. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Result
open Filter Topology
set_option synthInstance.maxSize 4096

def loading7 (r m : ℕ) (j : ℕ → ℕ) (n : ℕ) :=
  (j n:ℝ)/(((7*(2*(m+1))*(2*r+1) : ℕ):ℝ) * (side n:ℝ)^2)

def MolecularReservoir (r m : ℕ) (c U d μ t α J v g β : ℝ) :=
  let G := fun γ => Molecule.model r m U d μ t α g c (J*(1+v)*γ/2)
  ∃ (ρ K : ℝ → ℝ) (w : ℝ), 0.49 < w ∧ w < 1/2 ∧
    1/2 - 1/(1+Real.exp (β*g^2*J*w)) = w ∧
    (∀ γ : ℝ, |γ| < 201/500 → Tendsto (occupation (G γ) β) atTop (𝓝 (ρ γ))) ∧
    StrictMonoOn ρ fieldRange ∧ ContinuousOn ρ fieldRange ∧
    (∀ δ : ℝ, 0.90 ≤ δ → δ ≤ 1.10 → ∃! γ, γ ∈ fieldRange ∧ ρ γ = δ) ∧
    UniformPhase G (Molecule.corner r) β K fieldRange ∧
    ∃ W, ByDensity G (Molecule.corner r) β K ρ fieldRange (Set.Icc 0.90 1.10) W ∧
    ∀ γ ∈ fieldRange, |ρ γ - (7+2*γ)/7| < 0.0004 ∧
      let K₀ := β * (c*g^2 * (J * (w^2-γ^2)))
      let J₀ := K γ
      0 < K₀ ∧ 0 < J₀ ∧ |J₀-K₀| ≤ K₀⁻¹ ∧
        Macroscopic (G γ) (Molecule.corner r) (fun _ => none) β c J₀ ∧
        (0.90 ≤ ρ γ → ρ γ ≤ 1.10 → ∀ j : ℕ → ℕ,
          Tendsto (loading7 r m j) atTop (𝓝 (ρ γ)) →
          Macroscopic (Molecule.model r m U d μ t α g c 0) (Molecule.corner r)
            (fun n => some (j n)) β c J₀ ∧
          SpinWave.Local (values (Molecule.model r m U d μ t α g c 0) (Molecule.corner r)
            (fun n => some (j n)) β) id (W γ))

def MolecularEquivalence :=
  ∀ᶠ c : ℝ in atTop, ∀ᶠ r : ℕ in atTop, ∀ᶠ m : ℕ in atTop,
    0 < c ∧ ∃ g₀ : ℝ, 0 < g₀ ∧
    ∀ U d μ t α : ℝ, Seven.Region U d μ t α →
    ∃ J v : ℝ, 66.5 < J ∧ J < 69.7 ∧ 1.10 < v ∧ v < 1.25 ∧
      ∀ g β : ℝ, 0 < g → g ≤ g₀ → 0 < β → 1 ≤ β*g^2 → β*g^2 ≤ 2 →
        MolecularReservoir r m c U d μ t α J v g β

end Result
end Plaquette
