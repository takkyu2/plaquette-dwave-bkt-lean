module

public import Plaquette.CellStrength
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Transverse second moment in the physical grand canonical state.
All sums are taken in the original Fock space. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
open scoped Matrix.Norms.L2Operator
namespace Crystal
open Tensor Local Plaquette.Lattice Mirror
set_option synthInstance.maxSize 4096


variable {n d M : ℕ}


def moment (x : Grid n d) : Sq (bulk n d) :=
  (1/64:ℝ) • ∑ i, (sheet (atCell 64 x i)).x (negative x)

def strengths (n d : ℕ) (g β : ℝ) : ℝ :=
  ∑ x, distribution n d 64 g β (moment x * moment x)

def volume (n d : ℕ) := (Fintype.card (Grid n d) : ℝ)

theorem volume_pos (n d : ℕ) : 0 < volume n d := by unfold volume; positivity

theorem moment_tr (x : Grid n d) : (moment x)ᵀ = moment x := by
  simp only [moment,transpose_sum,transpose_smul,Rep.x_tr]

theorem to_strengths (hd : 0 < d) (hn : 64 + 2*n ≤ 70) (g β : ℝ) :
    (∑ x, blockEnergy (network hd hn) g β x) = strengths n d g β := by
  simp only [blockEnergy,actual,strengths]
  rfl

variable (hd : 0 < d) (hn : 64 + 2*n ≤ 70) {g β : ℝ}

theorem excess_bound (hg : 0 < g) (hi : g ≤ 10^(-18:ℤ)) (hb : 0 < β)
    (hc : 1/200 ≤ β*g^2) :
    distribution n d 64 g β (network hd hn).gain - (∑ e, (network hd hn).trialGain e) ≤
      4096*jj * strengths n d g β + (14175 - 504*jj)*volume n d := by
  rw [← actual hd hn,← to_strengths hd hn]
  exact score_cap (network hd hn) (by omega) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun a x _ => negative_step x a)
    ((network hd hn).cold hg.le hb hc) hg.le hi

theorem piece_size (n d : ℕ) :
    (Fintype.card (Piece n d 64) : ℝ) = 64 * volume n d := by
  simp [volume,Piece,mul_comm]

theorem from_score {z m v : ℝ} (hv : 0 ≤ v)
    (h : z ≤ 4096*jj*m + (14175-504*jj)*v) (h' : -(512.064*v) ≤ z) :
    0.074*v ≤ m := by
  apply le_of_mul_le_mul_left _ (show 0 < jj by linarith only [jj_range.1])
  linarith only [hv,h,h',mul_le_mul_of_nonneg_right jj_range.1.le hv]

include hd hn in
theorem transverse_bound (hg : 0 < g) (hi : g ≤ 10^(-18:ℤ)) (hb : 0 < β)
    (hc : 1 ≤ β*g^2) :
    0.074*volume n d ≤ strengths n d g β := by
  have ha : 1/200 ≤ β*g^2 := by linarith only [hc]
  have he := comparison hd hn hg hi hb ha
  rw [piece_size] at he
  apply from_score (volume_pos _ _).le (excess_bound hd hn hg hi hb ha)
  apply le_of_mul_le_mul_left _ (show 0 < β*g^2 by positivity)
  linarith only [he,mul_le_mul_of_nonneg_right hc (volume_pos n d).le]

end Crystal
end Plaquette
