module

public import Plaquette.MolSeamHome
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! All electronic operators disjoint from the chosen coarse cell commute with its full local algebra. -/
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


theorem distantPlate {u : Point n r} (hy : u.1 ≠ x) (z : Face r m) (j : Copy m) :
    Mol.Apart (sitePlate (x,z.1) z.2) (sitePlate u j) :=
  crossPlate (fun e => hy (congrArg (fun t : Point n r × Copy m => t.1.1) e.symm))

theorem flip_pass {κ : Type} [Fintype κ] [DecidableEq κ] {B : Sq κ} {Q : Rep κ}
    (h : ∀ A, Commute B (Q.atSite A)) (A : Op Orb) : Commute Bᵀ (Q.atSite A) := by
  have ht := Lattice.commute_tr (h Aᵀ)
  rwa [Q.tr,transpose_transpose] at ht

theorem part_pass (P : Tuning) (hr : 2 ≤ r) (c : ℝ)
    {p : Leg n r} (hu : (start p).1 ≠ x) (hv : (finish p).1 ≠ x)
    (z : Face r m) (A : Op Orb) :
    Commute (partHop P m c p) ((sitePlate (x,z.1) z.2).atSite A) := by
  rw [partHop,wire_real (start_diff hr p),stream]
  refine Commute.smul_left (Commute.sum_left _ _ _ fun o _ =>
    Commute.sum_left _ _ _ fun j _ => ?_) _
  exact Commute.sum_left _ _ _ fun i _ =>
    (shaft_far _ _ (distantPlate hu z _) (distantPlate hv z _) i _ _ A).symm

theorem home_pass (P : Tuning) (hy : y ≠ x) (v : Bead r)
    (z : Face r m) (A : Op Orb) :
    Commute (homeHop P m (y,v)) ((sitePlate (x,z.1) z.2).atSite A) := by
  rw [homeHop,Intra.T]
  apply Commute.smul_left
  apply Commute.smul_left
  exact Commute.sum_left _ _ _ fun e _ =>
    (beam_far _ _ (distantPlate (u:=(y,v)) hy z _) (distantPlate (u:=(y,v)) hy z _) A).symm

theorem weak_pass (P : Tuning) (hr : 2 ≤ r) (c : ℝ)
    (hy : y ≠ x) (z : Face r m) (A : Op Orb) :
    Commute (weak P r m c y) ((sitePlate (x,z.1) z.2).atSite A) := by
  rw [weak,detune,links_real]
  refine Commute.add_left ?_ (Commute.add_left
    (Commute.sum_left _ _ _ fun v _ => home_pass P hy v z A) ?_)
  · apply Commute.smul_left
    exact Commute.sum_left _ _ _ fun w _ =>
      (distantPlate (u:=(y,w.1)) hy z w.2).symm.left num_even _
  refine Commute.sum_left _ _ _ fun b _ => Commute.sum_left _ _ _ fun k _ => ?_
  have hc := part_pass P hr c (p:=((y,b),k.castSucc)) (x:=x) hy
    (by rw [finish_next]; exact hy) z
  exact (hc A).add_left (flip_pass hc A)


end Seam
end Mol
end Plaquette
