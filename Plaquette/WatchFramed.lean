module

public import Plaquette.WatchPlaced
public import Plaquette.WatchFees
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp

/-! Limits of vacuum probability, plane overlaps and their cross terms. -/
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


namespace Fold
open Surface
open Crystal (step)
open scoped Kronecker
variable {ι : Type} [Fintype ι] [DecidableEq ι]

open Surface.Bins Mol.Optic Time
variable {N m : ℕ} {β δ g : ℝ} {I J : Type}


open Surface.Phase Filter Topology

open Crystal.Layer (plane lhs rhs Opposed cov face_match plane_step)
variable (S : Solid n) (a : Fin n) (b : Cycle d)

variable (h : Band n d g β) (w : Window N m δ β)
include h w


def Z (hd : 0 < d) (g β : ℝ) := Time.partition ((S.transfer hd).total g) β

omit h w in
theorem Z_pos (hd : 0 < d) (g β : ℝ) : 0 < Z S hd g β :=
  Time.positive ((S.transfer hd).total_sym g) β

theorem base_limit :
    Tendsto (fun j => size (base S a b g β δ N m j)) atTop (𝓝 (Z S h.hd g β)) := by
  rw [Z,← plain S a b h.hd h.even h.pos w.mesh w.le]
  exact (panel S a b g β δ N m).vacuum_limit _ _ (board_grade ..)

theorem frame_limit (f : Grid n d → ℝ) :
    Tendsto (fun j => frame S a b g β δ N m j f) atTop
      (𝓝 (Q S h.hd g β δ N m f * Z S h.hd g β)) := by
  rw [Q,← measure_eq S h.hd,Z,div_mul_cancel₀ _ (Time.positive ((S.transfer h.hd).total_sym g) β).ne',
    quarter_eq S a b h.hd h.even h.pos w.mesh w.le]
  exact (panel S a b g β δ N m).converge_gram (circle N m) (ink S.l δ (desk a))
    _ _ _ (board_grade ..) (ink_odd S.l δ (desk a))

theorem cov_limit (f v : Grid n d → ℝ) :
    Tendsto (fun j => cov (frame S a b g β δ N m j) f v) atTop
      (𝓝 (cov (Q S h.hd g β δ N m) f v * Z S h.hd g β)) := by
  have ht := ((frame_limit S a b h w (f+v)).sub
    (frame_limit S a b h w (f-v))).div_const 4
  rw [← sub_mul,← div_mul_eq_mul_div] at ht
  exact ht

theorem beam_limit (c : Bool) :
    Tendsto (fun j => size (beam S a d g δ N m j c *ᵥ base S a b g β δ N m j)) atTop
      (𝓝 (cov (Q S h.hd g β δ N m) (plane a (lhs b c)) (plane a (rhs b c)) * Z S h.hd g β)) :=
  (cov_limit S a b h w _ _).congr' (Eventually.of_forall fun j =>
    (beam_acts S a b h.pos w.mesh.fine β N m j c).across (plane_step a b (bank d c)))

theorem gap_limit :
    Tendsto (fun j => size ((beam S a d g δ N m j false-beam S a d g δ N m j true) *ᵥ
      base S a b g β δ N m j)) atTop
      (𝓝 (cov (Q S h.hd g β δ N m)
        (plane a (lhs b false)-plane a (lhs b true)) (plane a (rhs b false)-plane a (rhs b true)) *
        Z S h.hd g β)) :=
  (cov_limit S a b h w _ _).congr' (Eventually.of_forall fun j =>
    ((beam_acts S a b h.pos w.mesh.fine β N m j false).sub
      (beam_acts S a b h.pos w.mesh.fine β N m j true)).across
      ((plane_step a b (bank d false)).sub (plane_step a b (bank d true))))

theorem pair_limit :
    Tendsto (fun j => base S a b g β δ N m j ⬝ᵥ
      ((beam S a d g δ N m j false * beam S a d g δ N m j true) *ᵥ base S a b g β δ N m j)) atTop
      (𝓝 (cov (Q S h.hd g β δ N m) (plane a (lhs b false)) (plane a (lhs b true)) * Z S h.hd g β)) :=
  (cov_limit S a b h w _ _).congr' (Eventually.of_forall fun j =>
    (beam_acts S a b h.pos w.mesh.fine β N m j false).along
      (beam_acts S a b h.pos w.mesh.fine β N m j true)
      (plane_step a b _).2.1 (plane_step a b _).2.1 (commute_beams S a d g δ N m j))

end Fold


end Dimer
end Mol
end Plaquette
