module

public import Plaquette.SevenLocal
public import Plaquette.SevenGate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! Two and only two ground states of the isolated seven-site molecule near the reference parameters.
All one-particle modes and every particle sector are included. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Seven
open Tensor Matrix

variable {U d μ t α : ℝ}

theorem Region.barrier (p : Region U d μ t α) : Barrier (h U d μ t α) := by
  intro z a b
  have k := p.change.neg.quad z
  rw [neg_sub,sub_mulVec,dotProduct_sub,core] at k
  unfold Clear bottom
  linarith only [Roster.barrier_bound z a b,k,quad_self z]

theorem doublet (p : Region U d μ t α) :
    ∃ x y : Vec, ∃ E : ℝ, Verified (h U d μ t α) x y E :=
  finish p p.barrier

theorem molecular_gap (u : |U-2| ≤ 1/10^12) (w : |d-517/1000| ≤ 1/10^12)
    (a : |μ| ≤ 1/10^12) (b : |t-1| ≤ 1/10^12) (c : |α| ≤ 1/10^12) :
    ∃ (s v : Vec) (E : ℝ),
      s ⬝ᵥ s = 1 ∧ v ⬝ᵥ v = 1 ∧ s ⬝ᵥ v = 0 ∧
      diagonal total *ᵥ s = (6:ℝ) • s ∧ diagonal total *ᵥ v = (8:ℝ) • v ∧
      h U d μ t α *ᵥ s = E • s ∧ h U d μ t α *ᵥ v = E • v ∧
      |E + 12.4886614361146| ≤ 2/10^10 ∧
      0.24161 < v ⬝ᵥ (pairD *ᵥ s) ∧ v ⬝ᵥ (pairD *ᵥ s) < 0.24164 ∧
      ∀ x : Vec, E*(x ⬝ᵥ x) + 0.0116 * ((x ⬝ᵥ x) - (s ⬝ᵥ x)^2 - (v ⬝ᵥ x)^2) ≤
        x ⬝ᵥ (h U d μ t α *ᵥ x) := by
  obtain ⟨s,v,E,k⟩ := doublet (U:=U) (d:=d) (μ:=μ) (t:=t) (α:=α) ⟨u,w,a,b,c⟩
  refine ⟨s,v,E,k.six.unit,k.eight.unit,charge_orth k.six.charge k.eight.charge (by norm_num),
    k.six.charge,k.eight.charge,k.six.eigen,k.eight.eigen,?_,k.transition.1,k.transition.2,
    k.toCouple.full⟩
  rw [show E + 12.4886614361146 = E-star by unfold star;ring]
  exact k.close6.energy

end Seven
end Plaquette
