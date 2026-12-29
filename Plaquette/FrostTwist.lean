module

public import Plaquette.FrostCharge
public import Plaquette.SailTrace
public import Plaquette.TideVacuum
import Mathlib.Tactic.Ring

/-! The marked path partition function is the original twisted electronic trace. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Mol.Dimer.Fold.Frost
open Matrix Tensor Plaquette.Lattice Surface Crystal Mirror Surface.Bins Mol.Optic
open scoped Plaquette.Seven Kronecker Matrix.Norms.L2Operator
set_option synthInstance.maxSize 4096
variable {n d R K N m : ℕ} {g β δ : ℝ} {X ι κ : Type}
    [Fintype X] [DecidableEq X] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

open Surface.Phase Filter Topology NormedSpace
open scoped Matrix.Norms.Operator

variable (S : Solid n) (hd : 0 < d) (he : Even d) (hg : 0 < g) (w : Window N m δ β)
  (a : Fin n) (b : Cycle d)
include hd he hg w

theorem wind (x : ℝ) :
    Tendsto (winding S a b g β δ N m x) atTop
      (𝓝 (Real.exp (-β*(-S.baseline d)) *
          (twistZ (S.physical d g) a b g S.ξ S.ζ β x).re)) := by
  have hs : slab S g a b = openSide S g a b - ((-S.baseline d)/2) • 1 := by
    rw [openSide,neg_div,neg_smul,sub_neg_eq_add,sub_add_cancel]
  have ht := wind_limit S a b hg.le w x
  rw [hs,shifted_run] at ht
  rw [phase_Z S g a b hd he]
  exact ht

theorem same :
    Fold.Z S hd g β =
      Real.exp (-β*(-S.baseline d)) * (twistZ (S.physical d g) a b g S.ξ S.ζ β 0).re := by
  have hz : Tendsto (fun j => size (base S a b g β δ N m j)) atTop (𝓝 (Fold.Z S hd g β)) := by
    rw [Fold.Z,← Fold.plain S a b hd he hg w.mesh w.le]
    exact (panel S a b g β δ N m).vacuum_limit _ _ (board_grade ..)
  refine tendsto_nhds_unique hz ?_
  refine (wind S hd he hg w a b 0).congr' (Eventually.of_forall fun j => ?_)
  have hx (I : Type) (f v : I → ℝ) : cs 0 f * v = v := by ext; simp [cs]
  rw [winding,hx]
  rfl

theorem twist :
    Rose.Twisted (cut S hd he hg w a b) (dial S hd he hg w a b)
      (Fold.Z S hd g β) (twistZ (S.physical d g) a b g S.ξ S.ζ β) := by
  intro t
  have hx := (wind S hd he hg w a b t).div_const (Fold.Z S hd g β)
  have heq : Real.exp (-β*(-S.baseline d)) * (twistZ (S.physical d g) a b g S.ξ S.ζ β t).re /
      Fold.Z S hd g β =
      (twistZ (S.physical d g) a b g S.ξ S.ζ β t).re /
        (twistZ (S.physical d g) a b g S.ξ S.ζ β 0).re := by
    rw [same S hd he hg w a b,mul_div_mul_left _ _ (Real.exp_pos _).ne']
  rw [heq] at hx
  simp only [Rose.start,Tide.vacuum]
  exact hx

omit w in
theorem loss (hb : 0 < β) (t : ℝ) (ht : 0 < t) :
    let z := twistZ (S.physical d g) a b g S.ξ S.ζ β
    2*((z 0).re / (z 0).re - (z t).re / (z 0).re) ≤ β*Mirror.response β z*t^2 := by
  dsimp only
  rw [← sub_div,← mul_div_assoc,
    div_le_iff₀ (trace_pos g a b (S.physical_sym hd g) S.ξ S.ζ β 0)]
  exact (trace_cost S g a b hd he hg.le hb ht).trans_eq (by ring)

end Mol.Dimer.Fold.Frost
end Plaquette
