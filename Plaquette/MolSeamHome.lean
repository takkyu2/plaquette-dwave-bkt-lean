module

public import Plaquette.MolSeamPrice
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Separate the shifted seven-site Hamiltonians, a scalar and the small operators inside each cell. -/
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


def localCharge (x : Site n) (z : Face r m) :=
  (sitePlate (x,z.1) z.2).atSite numberOp

def detune (P : Tuning) (r m : ℕ) (x : Site n) :=
  (-chemical P * P.g^2) • (∑ z : Face r m, localCharge x z)

def weak (P : Tuning) (r m : ℕ) (c : ℝ) (x : Site n) := detune P r m x + linksInside P r m c x

def bare (P : Tuning) (r m : ℕ) (x : Site n) := ∑ z : Face r m,
  (sitePlate (x,z.1) z.2).atSite (Mol.base P.l P.U P.d)

def offsetCost (P : Tuning) (r m : ℕ) (n : ℕ) : Op (Modes n r m) :=
  (Fintype.card (Face r m) * P.l.data.E) • (1:Op (Modes n r m))

theorem splitCell (P : Tuning) (r m : ℕ) (c : ℝ) (x : Site n) :
    onsite (hub P r m c) x = bare P r m x + offsetCost P r m n + weak P r m c x := by
  rw [atoms_real,weak,← add_assoc]
  refine congrArg (· + linksInside P r m c x) ?_
  have he : (∑ z : Face r m, (sitePlate (x,z.1) z.2).atSite (moleculeH P)) =
      ∑ b : Bead r, homeBase P m (x,b) := by rw [Fintype.sum_prod_type]; rfl
  rw [← he]
  simp only [moleculeH,bare,Mol.base,Seven.Prism.energy,detune,localCharge,map_add,map_sub,
    map_smul,map_one,sum_add_distrib,sum_sub_distrib,← smul_sum,sum_const,card_univ,
    ← Nat.cast_smul_eq_nsmul ℝ,offsetCost]
  module

theorem localCharge_bound (x : Site n) (z : Face r m) : Bound (localCharge x z) 14 := by
  rw [localCharge,physical_plate,tally_number]
  have hv (i : Space n r m) : (tally (Track.place (x,z.1) z.2) i:ℝ) ≤ 14 := by
    unfold tally
    push_cast
    refine (sum_le_card_nsmul _ _ (1:ℝ) (by intros; split <;> norm_num)).trans ?_
    norm_num [Orb]
  constructor <;> intro i <;> simpa [diagonal_apply,apply_ite (abs : ℝ → ℝ)] using hv i

theorem Cheap.weak_bound (h : Cheap P r m c) (x : Site n) :
    Bound (weak P r m c x) (P.g * inner r m) := by
  have hc : |-chemical P * P.g^2| ≤ 40*P.g := by
    rw [abs_mul,abs_neg,abs_of_nonneg (sq_nonneg P.g)]
    exact mul_le_mul (chemical_cost P.l h.gamma) (by nlinarith [h.small,h.pos])
      (sq_nonneg _) (by norm_num)
  refine (((Bound.sum_const (fun z : Face r m => localCharge_bound x z)).smul
    (-chemical P * P.g^2)).add (h.links_bound x)).mono ?_
  unfold inner
  linarith [mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α:=ℝ) (Fintype.card (Face r m)))]


end Seam
end Mol
end Plaquette
