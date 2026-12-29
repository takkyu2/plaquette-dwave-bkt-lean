module

public import Plaquette.HaloDensity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! Density, ensemble equivalence and the absolute inverse-width error in the electronic square model. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Result
open Filter Topology
set_option synthInstance.maxSize 4096


def occupation {P I E : Type} [Fintype P] [DecidableEq P] [Fintype I] [Fintype E]
    (G : Cell P I E) (β : ℝ) (n : ℕ) :=
  2 * thermal none (H G n) β (Matrix.diagonal fun a => (a.card : ℝ)) /
    (Fintype.card (Mode n P):ℝ)

def fieldRange := Set.Icc (-0.400 : ℝ) 0.400

def Reservoir (r m q c : ℕ) (U d X Y J Z h g lam β : ℝ) :=
  let G := fun γ => Square.model r m q U d g lam
    ((X-Y)/2 + ((h+γ*(J+Z))/2)*g^2)
  ∃ (ρ K : ℝ → ℝ) (w : ℝ), 0.49 < w ∧ w < 1/2 ∧
    1/2 - 1/(1+Real.exp (β*g^2*J*w)) = w ∧
    (∀ γ : ℝ, |γ| < 201/500 → Tendsto (occupation (G γ) β) atTop (𝓝 (ρ γ))) ∧
    StrictMonoOn ρ fieldRange ∧ ContinuousOn ρ fieldRange ∧
    (∀ δ : ℝ, 0.56 ≤ δ → δ ≤ 0.94 → ∃! γ, γ ∈ fieldRange ∧ ρ γ = δ) ∧
    UniformPhase G (Square.corner r) β K fieldRange ∧
    ∃ W, ByDensity G (Square.corner r) β K ρ fieldRange (Set.Icc 0.56 0.94) W ∧
    ∀ γ ∈ fieldRange, |ρ γ - (3+2*γ)/4| < 0.0012 ∧
      let K₀ := β * ((c:ℝ)*g^2 * (lam^2 * J * (w^2-γ^2)))
      let J₀ := K γ
      0 < K₀ ∧ 0 < J₀ ∧ |J₀-K₀| ≤ K₀⁻¹ ∧
        Macroscopic (G γ) (Square.corner r) (fun _ => none) β c J₀ ∧
        (0.56 ≤ ρ γ → ρ γ ≤ 0.94 → ∀ j : ℕ → ℕ,
          Tendsto (loading r m j) atTop (𝓝 (ρ γ)) →
          Macroscopic (Square.model r m q U d g lam 0) (Square.corner r)
            (fun n => some (j n)) β c J₀ ∧
          SpinWave.Local (values (Square.model r m q U d g lam 0) (Square.corner r)
            (fun n => some (j n)) β) id (W γ))

def Equivalence :=
  ∀ᶠ c : ℕ in atTop, ∀ᶠ a : ℕ in atTop, ∀ᶠ m : ℕ in atTop,
    let r := 4*a+3
    let q := (a+1)*c
    0 < c ∧ 2*q+1 < m+1 ∧ ∃ g₀ : ℝ, 0 < g₀ ∧
    ∀ U d : ℝ, 3/2 ≤ U → U ≤ 3 → -(1/10) ≤ d → d ≤ 13/20 →
    ∃ X Y J Z h : ℝ, Crossing U d X Y ∧ 38 < J ∧ J < 364 ∧ 31 < Z ∧
      11/100 < J-Z ∧ |h| ≤ 3 ∧
      ∀ g lam β : ℝ, 0 < g → g ≤ g₀ → 9/10 ≤ lam → lam ≤ 11/10 → 0 < β →
        1 ≤ β*g^2 → β*g^2 ≤ 2 → Reservoir r m q c U d X Y J Z h g lam β


end Result
end Plaquette
