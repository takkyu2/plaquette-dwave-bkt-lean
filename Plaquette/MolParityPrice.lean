module

public import Plaquette.MolTotalBit
public import Plaquette.ParityPrice
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Half the isolated high-space energy pays for the occupation parity of a coarse cell. -/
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

def seat (l : Mol.Levels) (U d : ℝ) (v : Site n) (z : Face r m) :=
  retain (localRep v z) l U d

def paycell (r m : ℕ) (l : Mol.Levels) (U d : ℝ) (v : Site n) :=
  ∑ z : Face r m, seat l U d v z

theorem ambient_odd (v : Site n) (z : Face r m) :
    (doubled n r m).op (event (fun s => oddBit (tally (fixture v z) s))) =
      event (fun i : Labels n r m => oddBit (tally (fixture v z) i.1.val)) := by
  rw [doubled_op]
  ext ⟨i,b⟩ ⟨j,c⟩
  by_cases hij : i = j
  · subst j
    cases b <;> cases c <;> simp [event,dbl,block]
  have h : i.val ≠ j.val := fun he => hij (Subtype.ext he)
  simp [event,dbl,block,diagonal_apply_ne _ h,diagonal_apply_ne _ (show (i,b) ≠ (j,c)
    from fun he => hij (congrArg Prod.fst he))]

theorem face_dominates (h : Mol.Matches l U d) (v : Site n) (z : Face r m)
    (x : Labels n r m → ℝ) :
    Mol.gap/2 * (x ⬝ᵥ (event (fun i : Labels n r m =>
      oddBit (tally (fixture v z) i.1.val)) *ᵥ x)) ≤ x ⬝ᵥ (seat l U d v z *ᵥ x) := by
  have ht := event_proj (fun i : Labels n r m => oddBit (tally (fixture v z) i.1.val))
  rw [← ambient_odd] at ht ⊢
  refine le_trans ?_ (retain_gap (localRep v z) h x)
  exact mul_le_mul_of_nonneg_left (subprojection ht ((localRep v z).proj (high_proj l))
    (by
      change _ * (doubled n r m).op ((install (fixture v z) z.2.1).atSite (high l)) = _
      rw [← map_mul,tally_high]) x) (by norm_num [Mol.gap])

theorem cell_dominates (h : Mol.Matches l U d) (v : Site n) (x : Labels n r m → ℝ) :
    Mol.gap/2 * (x ⬝ᵥ (oddAt pbit v *ᵥ x)) ≤ x ⬝ᵥ (paycell r m l U d v *ᵥ x) := by
  rw [paycell,sum_mulVec,dotProduct_sum]
  refine le_trans ?_ (sum_le_sum (s:=univ) fun z _ => face_dominates h v z x)
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num [Mol.gap])
  simp only [oddAt,event_sum]
  rw [sum_comm (s:=(univ:Finset (Face r m)))]
  refine sum_le_sum fun i _ => ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (oddbit_total _) (sq_nonneg _)

end Seam
end Mol
end Plaquette
