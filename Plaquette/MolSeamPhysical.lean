module

public import Plaquette.MolSeamExposure
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Closing the local hypotheses of the parity-seam theorem on the subdivided seven-site molecular array. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open scoped Plaquette.Seven
open Matrix Tensor NormedSpace
namespace Seam
open Plaquette.Odd Net
open scoped symmDiff Matrix.Norms.Operator

open Mol.Track
open Molecule (Atom Inside)
set_option synthInstance.maxSize 4096
variable {n r m : ℕ} {l : Levels} {U d g μ β τ b γ : ℝ}

open Plaquette.Track Plaquette.Mol.Cellar Plaquette.Mol.Cellar.Wire
open Molecule (viaF M)
variable {P : Tuning} {c : ℝ} {x y : Site n}


open Harmonic

theorem pan_physical (h : Cheap P r m c) (n : ℕ) (t : AnglesR) :
    Physical (pan (hub P r m c) n t) P.l P.U P.d (P.g * size r m) := by
  let C := pan (hub P r m c) n t
  have hv (e : Bond n) : Bound (C.v e) (P.g * out m) :=
    h.axis_bound e e.2 (t e.2)
  have hs : out m ≤ size r m := by
    unfold size
    have hi : 0 ≤ inner r m := by unfold inner; positivity
    linarith [out_nn m]
  refine ⟨rfl,mul_nonneg h.pos (size_nn _ _),fun e =>
    (hv e).mono (mul_le_mul_of_nonneg_left hs h.pos),?_⟩
  intro s x z
  have ht (e : Bond n) : Bound (C.on s e) (P.g * out m) :=
    ((hv e).smul (tag s e)).mono (by unfold tag;split <;> norm_num)
  refine ⟨(doubled n r m).op (weak P r m c x) + ∑ e ∈ starAt x, C.on s e,?_,?_⟩
  · refine (((doubled n r m).bound (h.weak_bound x)).add (Bound.sum
      (b:=fun _ => P.g * out m) (d:=starAt x) (fun e _ => ht e))).mono ?_
    rw [sum_const,nsmul_eq_mul,size,mul_add,add_le_add_iff_left,mul_left_comm P.g]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast stars_card x)
      (mul_nonneg h.pos (out_nn m))
  intro A
  have hw : Commute ((∑ e, C.on s e) - ∑ e ∈ starAt x, C.on s e)
      ((localRep x z).atSite A) := by
    rw [← sum_sdiff_eq_sub (subset_univ _)]
    refine Commute.sum_left _ _ _ fun e he => ?_
    exact (axis_cut P h.enough c x z e.2 (t e.2) (mem_sdiff.mp he).2 A).smul_left _
  rw [Board.base]
  change Commute (Flux.home (hub P r m c) n + (∑ e, C.on s e) - _ - _) _
  convert (home_cut P h.enough c x z A).add_left hw using 1
  abel


end Seam
end Mol
end Plaquette
