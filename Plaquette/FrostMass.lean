module

public import Plaquette.FrostTransform
public import Plaquette.OpticL1
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Normalizing the two uniform channels in the eigenmode coordinates. -/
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

theorem amp_pos : 0 < Tide.amplitude := by norm_num [Tide.amplitude]

theorem plain_norm (K : ℕ) (b q : Bool) : ‖plain K b q‖ = Tide.amplitude / K := by
  rw [plain,Rose.dye_norm,abs_div,abs_mul,abs_of_pos amp_pos,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) K)]
  cases b <;> cases q <;> simp [sign,Mol.polarity]

def rent (l : Levels) (m : ℕ) (δ : ℝ) :=
  (1/200) / (4*Tide.amplitude*∑ a : Fin m, |mult l δ a|)

theorem rent_nn (l : Levels) (m : ℕ) (δ : ℝ) : 0 ≤ rent l m δ := by
  have := amp_pos
  unfold rent; positivity

theorem mult_pos (l : Levels) (hm : Mesh m δ) : 0 < ∑ a : Fin m, |mult l δ a| := by
  by_contra! hc
  have hz (a : Fin m) : mult l δ a = 0 := by
    apply abs_nonpos_iff.mp
    exact (single_le_sum (f:=fun a => |mult l δ a|) (fun _ _ => abs_nonneg _) (mem_univ a)).trans hc
  have he : 0 < ∑ a : Fin m, mult l δ a ^ 2 := by
    rw [mult_norm]; have := hm.positive l; positivity
  simp [hz] at he

theorem budget_eq (l : Levels) (hm : Mesh m δ) (hk : 0 < K) (b : Bool) :
    rent l m δ * ∑ t, ‖palette l δ K m b t‖ = (1/100)/2 := by
  have he : ∑ t, ‖palette l δ K m b t‖ = 4*Tide.amplitude*∑ a : Fin m, |mult l δ a| := by
    simp only [Panel,Profile,Fintype.sum_prod_type,palette_eq,norm_mul,plain_norm,
      Complex.norm_real,Real.norm_eq_abs,← Finset.mul_sum,sum_const,card_univ,
      Fintype.card_bool,Fintype.card_fin,nsmul_eq_mul]
    push_cast
    field_simp
    ring
  rw [he,rent,div_mul_cancel₀ _ (mul_pos (mul_pos (by norm_num) amp_pos) (mult_pos l hm)).ne']
  norm_num

theorem bins (l : Levels) (hm : Mesh m δ) :
    ∑ i : Fin m, ∑ j : Fin m, |mass l δ i j| ≤ 25/8 := by
  have hp := hm.positive l
  simp only [mass,abs_div,abs_of_pos (show 0 < 8*total l m δ by positivity),← sum_div]
  rw [div_le_iff₀ (by positivity)]
  linarith only [hm.l1 l]

end Mol.Dimer.Fold.Frost
end Plaquette
