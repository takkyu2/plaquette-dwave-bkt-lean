module

public import Plaquette.MolSeamFar
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! The untwisted intra-cell part with one molecular energy and one weak remainder removed. -/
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


theorem canon_local (x : Site n) (z : Face r m) (A : Op Orb) :
    (localRep x z).atSite A =
      (doubled n r m).op ((sitePlate (x,z.1) z.2).atSite A) := rfl

theorem bare_local (x : Site n) (P : Tuning) (r m : ℕ) :
    (doubled n r m).op (bare P r m x) = (2:ℝ) • paycell r m P.l P.U P.d x := by
  rw [bare,map_sum,paycell,smul_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [seat,retain,smul_smul,canon_local]
  norm_num

theorem home_local (P : Tuning) (n r m : ℕ) (c : ℝ) :
    Flux.home (hub P r m c) n =
      (2:ℝ) • reserve r m P.l P.U P.d (univ:Finset (Site n)) +
      (∑ _ : Site n, (doubled n r m).op (offsetCost P r m n)) +
      ∑ y : Site n, (doubled n r m).op (weak P r m c y) := by
  rw [Flux.home,← doubled_op,map_sum]
  simp only [splitCell,map_add,bare_local,sum_add_distrib,← smul_sum,reserve]

theorem home_cut (P : Tuning) (hr : 2 ≤ r) (c : ℝ) (x : Site n) (z : Face r m) (A : Op Orb) :
    Commute (Flux.home (hub P r m c) n - (2:ℝ) • seat P.l P.U P.d x z -
      (doubled n r m).op (weak P r m c x)) ((localRep x z).atSite A) := by
  have hr₁ := (reserve_local x z P.l P.U P.d (mem_univ x) A).smul_left (2:ℝ)
  have hr₂ : Commute (∑ _ : Site n, (doubled n r m).op (offsetCost P r m n))
      ((localRep x z).atSite A) := by
    refine Commute.sum_left _ _ _ fun _ _ => ?_
    rw [offsetCost,map_smul,map_one]
    exact (Commute.one_left _).smul_left _
  have hr₃ : Commute ((∑ y : Site n, (doubled n r m).op (weak P r m c y)) -
      (doubled n r m).op (weak P r m c x)) ((localRep x z).atSite A) := by
    rw [← add_sum_erase _ _ (mem_univ x),add_sub_cancel_left]
    exact Commute.sum_left _ _ _ fun y hy =>
      (weak_pass P hr c (mem_erase.mp hy).1 z A).map (doubled n r m).op
  rw [home_local]
  convert (hr₁.add_left hr₂).add_left hr₃ using 1
  module

theorem axis_cut (P : Tuning) (hr : 2 ≤ r) (c : ℝ) (x : Site n)
    (z : Face r m) (i : Bool) (t : ℝ) {e : Bond n} (he : e ∉ starAt x) (A : Op Orb) :
    Commute (Flux.axis (hub P r m c) i t e) ((localRep x z).atSite A) := by
  have hn := mt star_iff.mpr he
  have hf (B : Op Orb) :
      Commute (transfer (hub P r m c) e) ((sitePlate (x,z.1) z.2).atSite B) := by
    rw [← last_hop]
    exact part_pass P hr c (p:=(e,Fin.last r)) (x:=x) (fun h => hn (.inl h))
      (by rw [finish_last]; exact fun h => hn (.inr h)) z B
  have ht (B : Op Orb) : Commute (Flux.turn (block none (transfer (hub P r m c) e))
      (Flux.weight i e) t) ((localRep x z).atSite B) := by
    have hc := (hf B).map (doubled n r m).op
    rw [canon_local,Flux.turn,Flux.oriented,← multiply_left]
    apply Commute.mul_left
    · rw [doubled_op];exact central_mul _ _
    · rw [← doubled_op]; exact hc
  exact (ht A).add_left (flip_pass ht A)


end Seam
end Mol
end Plaquette
