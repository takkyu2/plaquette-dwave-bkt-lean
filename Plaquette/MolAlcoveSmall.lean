module

public import Plaquette.MolAlcoveEscape
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NoncommRing

/-! The same explicit temperature threshold absorbs the conservative neighboring-sector factor. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Mol
open scoped Plaquette.Seven
open Matrix Tensor NormedSpace Mol.Cellar.Duo
open Plaquette.Alcove (mean mass State positive upper slice slice_proj weights leakage
  mean_one swap swap_identity minute)
namespace Alcove
variable {ι τ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ]
    {l : Levels} {U d β r : ℝ} {j k : ℤ}

structure Mild (β r : ℝ) : Prop where
  large : 100000000 ≤ β
  rate : β*r^2 ≤ 1/100000000

theorem Mild.nn (hb : Mild β r) : 0 ≤ β := by linarith [hb.large]

theorem Mild.small (hb : Mild β r) {q : ℝ} (hq : 0 ≤ q)
    (he : β * gap * q ≤ 16 * β * r^2 / gap + 65536 * Real.exp (200 - β * gap / 2)) :
    q ≤ 1/1000 ∧ β*(2*r*Real.sqrt q) ≤ 1/4 := by
  have ht : 65536 * Real.exp (200 - β * gap / 2) ≤ 1/8 := by
    rw [← neg_sub,Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
    unfold gap
    linarith [Real.add_one_le_exp (β * (29/2500) / 2-200),hb.large]
  have h := mul_le_mul_of_nonneg_left (Gibbs.absorb
    (show 0 < gap by norm_num [gap]) r hq) hb.nn
  rw [show gap = (29:ℝ)/2500 by norm_num [gap]] at he ht h
  constructor
  · linarith only [mul_le_mul_of_nonneg_right hb.large hq,he,ht,hb.rate]
  linarith only [h,he,ht,hb.rate]

end Alcove
end Mol
end Plaquette
