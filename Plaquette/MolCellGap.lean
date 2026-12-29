module

public import Plaquette.MolCellVolume
public import Plaquette.CellGap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Projection products and the full electronic excitation gap at one vertex. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open scoped Plaquette.Seven
open Plaquette.Cellar

namespace Cellar
open Matrix NormedSpace Tensor Plaquette.Lattice Crown Filter Topology
open scoped Matrix.Norms.L2Operator
variable {ι κ α : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

variable {J : Type} [Fintype J] [DecidableEq J]
open scoped Kronecker

variable {l : Levels} {d U : ℝ}

variable {M : Tag J → Rep κ} {i j : Tag J} {A B : Op Orb} {X Y : Sq κ}

variable {μ : Sq κ →ₗ[ℝ] ℝ}

theorem unit_gap (h : Matches l U d) (S : Rep κ) (hl : Law μ) :
    gap * μ (1-S.atSite (low l)) ≤ μ (S.atSite (base l U d)) := by
  have hh := (sym l U d).sub ((high_proj l).symm.smul gap)
  obtain ⟨T,ht⟩ := root_sq hh (by
    intro x
    rw [sub_mulVec,dotProduct_sub,smul_mulVec,dotProduct_smul,smul_eq_mul]
    exact sub_nonneg.mpr (high_gap h x))
  have he := hl.square (S.atSite T)
  rwa [← S.tr,← map_mul,← ht,map_sub,map_smul,Mol.high,map_sub,map_smul,map_sub S.atSite,map_one,
    smul_eq_mul,sub_nonneg] at he

def core (M : Tag J → Rep κ) (l : Levels) (U d : ℝ) :=
  ∑ i, (M i).atSite (base l U d)

theorem core_gap (hb : Back M) (h : Matches l U d) (hl : Law μ) :
    gap * μ (1-(board hb l).full.P) ≤ μ (core M l U d) := by
  rw [core,map_sum,Panel.full_P]
  have hh := pack_high hl ((board hb l).gate_sep univ)
    (fun i _ => ((board hb l).cell i).proj)
  refine (mul_le_mul_of_nonneg_left hh (by norm_num [gap] : 0 ≤ gap)).trans ?_
  rw [Finset.mul_sum]
  exact sum_le_sum fun i _ => by rw [gate_at];exact unit_gap h (M i) hl

end Cellar
end Mol
end Plaquette
