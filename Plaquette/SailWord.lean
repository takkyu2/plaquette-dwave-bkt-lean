module

public import Plaquette.WatchLoss
public import Plaquette.WindTrace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp

/-! The characteristic function of the near-face count is the trace of a phase-weighted matrix exponential. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open scoped Plaquette.Seven Matrix.Norms.Operator
open Matrix Tensor Plaquette.Lattice
open Mol.Cellar

namespace Dimer
open Crystal Mirror
open Crystal (step)
set_option synthInstance.maxSize 4096
variable {κ : Type} [Fintype κ] [DecidableEq κ] {n d : ℕ}


namespace Fold
open Surface
open Crystal (step)
open scoped Kronecker
variable {ι : Type} [Fintype ι] [DecidableEq ι]

open Surface.Bins Mol.Optic Time
variable {N m : ℕ} {β δ g : ℝ} {I J : Type}


open Surface.Phase Filter Topology

open NormedSpace

variable (S : Solid n) (a : Fin n) (b : Cycle d)

def phased (d : ℕ) (g : ℝ) : Mirror.Field (Fock (Strip a d)) :=
  ∑ i : Gate a d, (g*channelRate S i.2.1 i.2.2.1) • wave (panelLink a i) (selected i)

theorem waves (d : ℕ) (hg : 0 ≤ g) : Waves _ (phased S a d g) :=
  Waves.sum _ fun _ _ => (Waves.base _ _).scale (mul_nonneg hg (rate_nn S _ _))

variable {α : Type}

theorem board_gate (hg : 0 ≤ g) {w : α → ℝ} (hw : ∀ u, 0 ≤ w u) (u : α)
    {r : ℝ} (hr : 0 ≤ r) :
    Phase.atom ((board S g a b w).dilute r) selected u =
      Mirror.gate (slab S g a b) (phased S a d g) (r*w u) := by
  have he (i : Gate a d) :
      wave (((board S g a b w).dilute r).pass u i) (selected i) =
        (r*w u) • ((g*channelRate S i.2.1 i.2.2.1) • wave (panelLink a i) (selected i)) := by
    change wave (Real.sqrt r • Real.sqrt (w u*(g*channelRate S i.2.1 i.2.2.1)) • panelLink a i) _ = _
    rw [wave_scale,wave_scale,Real.mul_self_sqrt hr,
      Real.mul_self_sqrt (mul_nonneg (hw u) (mul_nonneg hg (rate_nn S _ _))),
      smul_smul,smul_smul,mul_assoc]
  rw [Phase.atom,Mirror.gate,phased]
  simp only [he,← Finset.smul_sum]
  change wave (1 + r • w u • slab S g a b) 0 + _ = _
  rw [smul_smul]

theorem word_limit (hg : 0 ≤ g) {w : α → ℝ} (hw : ∀ u, 0 ≤ w u) (l : List α) (x : ℝ) :
    Tendsto (fun j => Phase.word ((board S g a b w).dilute (dt j)) selected (subdivide j l) x)
      atTop (𝓝 (Mirror.run (slab S g a b) (phased S a d g) (l.map w).sum x)) := by
  induction l with
  | nil => simp [Phase.word,subdivide,Mirror.run]
  | cons u l ih =>
    rw [List.map_cons,List.sum_cons,run_add]
    refine ((gate_limit _ _ _ _).mul ih).congr' ?_
    filter_upwards with j
    simp only [Phase.word,subdivide,List.flatMap_cons,List.map_append,List.map_replicate,
      List.prod_append,List.prod_replicate,Pi.mul_apply,Pi.pow_apply,
      board_gate S a b hg hw _ (show 0 ≤ dt j by unfold dt;positivity)]

theorem wind_limit (hg : 0 ≤ g) (w : Window N m δ β) (x : ℝ) :
    Tendsto (winding S a b g β δ N m x) atTop
      (𝓝 (Mirror.read (Mirror.run (slab S g a b) (phased S a d g) β) x)) := by
  have hl := word_limit S a b hg (duration_nn w.mesh w.le) (circle N m)
  rw [total_duration N β w.mesh] at hl
  exact (Mirror.Kernel.limit hl x).congr'
    (Eventually.of_forall fun j => (phase_vacuum _ _ _ j x).symm)

end Fold


end Dimer
end Mol
end Plaquette
