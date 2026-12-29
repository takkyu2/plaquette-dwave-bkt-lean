module

public import Plaquette.MolParityPrice
public import Plaquette.MolRigMotion
public import Plaquette.ReserveStrip
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Bounds on restricted sums of half the bare energy. -/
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

def reserve (r m : ℕ) (l : Mol.Levels) (U d : ℝ) (X : Finset (Site n)) :=
  ∑ v ∈ X, paycell r m l U d v

theorem reserve_covers (h : Mol.Matches l U d) (A : Finset (Bond n))
    (x : Labels n r m → ℝ) :
    (Mol.gap/8) * (∑ e ∈ A, pairCost pbit x e) ≤
      x ⬝ᵥ (reserve r m l U d (vertices A) *ᵥ x) := by
  rw [reserve,sum_mulVec,dotProduct_sum]
  refine le_trans ?_ (sum_le_sum fun v _ => cell_dominates h v x)
  rw [← Finset.mul_sum]
  have hv := vertex_sum A (fun v => x ⬝ᵥ (oddAt pbit v *ᵥ x))
    (fun _ => (event_proj _).nonneg _)
  exact (mul_le_mul_of_nonneg_left hv (by norm_num [Mol.gap] : 0 ≤ Mol.gap/8)).trans_eq
    (by ring)

theorem reserve_sym (l : Mol.Levels) (U d : ℝ) (r m : ℕ) (X : Finset (Site n)) :
    (reserve r m l U d X).IsSymm := by
  refine symm_sum _ _ fun v => symm_sum _ _ fun z => ?_
  have hs : (Mol.base l U d).IsSymm := Mol.sym l U d
  rw [seat,retain]
  exact (show ((localRep v z).atSite (Mol.base l U d)).IsSymm by
    rw [IsSymm,← Rep.tr,hs.eq]).smul _

theorem seat_away {v u : Site n} {z w : Face r m} (h : (u,w) ≠ (v,z))
    (l : Mol.Levels) (U d : ℝ) (A : Op Mol.Orb) :
    Commute (seat l U d u w) ((localRep v z).atSite A) := by
  have ha : ((u,w.1),w.2) ≠ ((v,z.1),z.2) := by
    intro e
    apply h
    exact congrArg (fun p : Plaquette.Track.Point n r × Copy m => (p.1.1,p.1.2,p.2)) e
  have he := (crossPlate ha).left (Cellar.Duo.base_pass l U d) A
  exact (he.map (doubled n r m).op).smul_left _

end Seam
end Mol
end Plaquette
