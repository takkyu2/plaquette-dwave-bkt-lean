module

public import Plaquette.MolPaintPrice
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! One temperature window for the quarter-turn interpolation at fixed molecular multiplicity. -/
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

variable (S : ℝ)

def ceiling (r m : ℕ) (S b : ℝ) :=
  ((Fintype.card (Face r m):ℝ) + 1) * (32768 + 16 * b * S^2/Mol.gap)
def cost (r m : ℕ) (S b : ℝ) :=
  (5+2*(Fintype.card (Face r m):ℝ)) * ceiling r m S b

def radius (r m : ℕ) (S b τ : ℝ) := 8 * Real.exp (cost r m S b) / τ

def threshold (r m : ℕ) (S b τ : ℝ) :=
  min 1 (Mol.gap / (64 * price (radius r m S b τ) * (1+S)))

theorem ceiling_nn (r m : ℕ) (hb : 0 ≤ b) : 0 ≤ ceiling r m S b := by
  unfold ceiling Mol.gap
  positivity

theorem radius_gt (r m : ℕ) (hb : 0 ≤ b) (ht : 0 < τ) (ht' : τ ≤ 1) :
    1 < radius r m S b τ := by
  have hp := ceiling_nn S r m hb
  have he : 1 ≤ Real.exp (cost r m S b) :=
    Real.one_le_exp_iff.mpr (by unfold cost; positivity)
  exact (lt_div_iff₀ ht).mpr (by linarith)

theorem threshold_pos (r m : ℕ) (hs₀ : 0 ≤ S) (hb : 0 ≤ b) (ht : 0 < τ) (ht' : τ ≤ 1) :
    0 < threshold r m S b τ := by
  have hp := price_pos (radius_gt S r m hb ht ht')
  unfold threshold Mol.gap
  positivity


theorem common_cost (r m : ℕ) (hβ : 0 ≤ β) (hb : β*g^2 ≤ b) :
    payment r m β (g*S) ≤ ceiling r m S b ∧ debit β (g*S) ≤ ceiling r m S b := by
  have he : β*(g*S)^2 ≤ b*S^2 := by
    rw [mul_pow,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hb (sq_nonneg S)
  have h₀ := (mul_nonneg hβ (sq_nonneg g)).trans hb
  have hd : debit β (g*S) ≤ 32768 + 16*b*S^2/Mol.gap := by
    exact add_le_add_right (div_le_div_of_nonneg_right (by linarith only [he])
      (show 0 ≤ Mol.gap by norm_num [Mol.gap])) _
  have hi := mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α:=ℝ) (Fintype.card (Face r m)))
  unfold payment ceiling
  have hu : 8*β*(g*S)^2/Mol.gap ≤ 16*b*S^2/Mol.gap :=
    div_le_div_of_nonneg_right (by linarith [mul_nonneg hβ (sq_nonneg (g*S))])
      (by norm_num [Mol.gap])
  constructor
  · rw [add_mul, one_mul]
    exact add_le_add hi (hu.trans (le_add_of_nonneg_left (by norm_num)))
  · linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) (Fintype.card (Face r m)))
      (debit_pos hβ (g*S))]

theorem small {S : ℝ} (hs₀ : 0 ≤ S)
    (hg : 0 ≤ g) (hg' : g ≤ threshold r m S b τ)
    (hb : 0 ≤ b) (ht : 0 < τ) (ht' : τ ≤ 1) :
    8 * price (radius r m S b τ) * (g*S) ≤ Mol.gap / 8 := by
  obtain ⟨_,hg₂⟩ := le_min_iff.mp hg'
  have hp := price_pos (radius_gt S r m hb ht ht')
  have hd := (le_div_iff₀ (by positivity)).mp hg₂
  linarith [mul_nonneg hg hp.le]

theorem cost_count {S : ℝ} (hb : 0 ≤ b) {x y : ℝ}
    (hx : x ≤ ceiling r m S b) (hy : y ≤ ceiling r m S b)
    {s A : Finset (Bond n)} (hs : s.card ≤ 5 * side n) (ha : A.card = side n) :
    (vertices A).card * (Fintype.card (Face r m) * y) + s.card*x ≤ side n * cost r m S b := by
  have hv : (vertices A).card ≤ 2 * A.card :=
    (card_union_le _ _).trans ((Nat.add_le_add card_image_le card_image_le).trans_eq (two_mul _).symm)
  rw [ha] at hv
  have hv' : ((vertices A).card : ℝ) ≤ 2 * side n := by exact_mod_cast hv
  have hs' : (s.card : ℝ) ≤ 5 * side n := by exact_mod_cast hs
  have hc := ceiling_nn S r m hb
  unfold cost
  calc
    _ ≤ 2 * (side n : ℝ) * (Fintype.card (Face r m) * ceiling r m S b) +
        5 * side n * ceiling r m S b := by
      apply add_le_add
      · exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hy (by positivity))
          (by positivity)).trans (mul_le_mul_of_nonneg_right hv' (by positivity))
      · exact (mul_le_mul_of_nonneg_left hx (by positivity)).trans
          (mul_le_mul_of_nonneg_right hs' hc)
    _ = _ := by ring


end Seam
end Mol
end Plaquette
