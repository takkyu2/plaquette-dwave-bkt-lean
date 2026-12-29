module

public import Plaquette.SpecDimer
public import Plaquette.PlaneBridge
public import Plaquette.BlurResult
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-! Long-range order, Yang condensation, and the equilibrium response of the explicit two-molecule lattice. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
namespace Dimer
namespace Direct
open scoped Plaquette.Seven Matrix.Norms.L2Operator
open Matrix Plaquette.Lattice Crystal
open Seven (slot)
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
variable {n d : ℕ}
variable (u : Index n d)

open Filter Topology
variable {U D μ t α r ξ ζ : ℝ}

theorem genuine (h : Spec.Dimer.Range n U D μ t α r ξ ζ) :
    Range n U D μ t α r ξ ζ :=
  ⟨h.dimensions,Result.single_region h.single,h.scale,h.ratio,h.complement,h.off⟩

theorem condensation : Spec.Result.Condensation := by
  intro n U D μ t α r ξ ζ hP g hg hi d he hl β hb hc
  have h := (crystal_order (genuine hP) hg hi he hl).1 β hb hc
  dsimp only
  rw [direct_h]
  refine ⟨fun σ => ?_,h.2⟩
  have hm := h.1 σ
  simp only [uniformMass,measure] at hm
  exact hm

theorem long_range : Spec.Result.LongRange := by
  intro n U D μ t α r ξ ζ hP g hg hi d hd he β hb σ
  simp only [direct_h,direct_corr]
  rcases hb with hb|hb
  · exact crystal_joint_pointwise (genuine hP) hg hi hd he β hb σ
  exact crystal_pointwise (genuine hP) hg hi hd he β hb σ

theorem rigidity : Spec.Result.Rigidity := by
  refine ⟨crystalScale_pos,?_⟩
  intro n U D μ t α r ξ ζ hP g hg hi d he hl β hc ht hv a b
  have h := crystal_stiffness (genuine hP) hg hi he hl hc ht hv a b
  simp only [direct_h,Spec.Dimer.stiffness,direct_z]
  exact h

end Direct
end Dimer
end Mol
end Plaquette
