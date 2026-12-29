module

public import Plaquette.LaceAngle
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-! Directional thermodynamic limit. The twist is a pair angle and F is the total free energy. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
open Filter Topology
namespace Result

def Smooth (F : ℕ → ℝ → ℝ → ℝ) (β K : ℝ) :=
  HasDerivAt (deriv (SpinWave.shift β K)) (PairLimit.variance K / β) 0 ∧
  ∀ (r : ℕ) (d : ℝ × ℝ),
    let A := fun n (p : ℝ × ℝ) t => F n (p.1+t*d.1) (p.2+t*d.2) - F n 0 0
    let a := fun (p : ℝ × ℝ) t => SpinWave.shift β K (p.1+t*d.1) + SpinWave.shift β K (p.2+t*d.2)
    (∀ p, Differentiable ℝ (iteratedDeriv r (a p))) ∧
    (∀ᶠ n in atTop, ∀ p, Differentiable ℝ (iteratedDeriv r (A n p))) ∧
    TendstoUniformly (fun n p => iteratedDeriv r (A n p) 0) (fun p => iteratedDeriv r (a p) 0) atTop

end Result
end Plaquette
