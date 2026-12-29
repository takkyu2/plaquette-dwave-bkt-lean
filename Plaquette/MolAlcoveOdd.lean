module

public import Plaquette.MolAlcoveHops
public import Plaquette.MolAlcoveTight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NoncommRing

/-! A bound on odd cell occupancy at a fixed count, uniform before or after the bond deformation. -/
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
open Mol.Track Mol.Seam Plaquette.Track
set_option synthInstance.maxSize 4096
variable {τ : Type} [Fintype τ] [DecidableEq τ] {n r m : ℕ}
    {l : Levels} {U d β g b : ℝ} {j k : ℤ}
    {f : Amplify (Space n r m) τ} {V : Bond n → Sq τ} {Y : Sq τ}

open Mol.Cellar.Wire
open Square (changeEdge twoWay)
variable {P : Tuning} {c : ℝ} {x y : Site n}

open Plaquette.Odd Net
open Plaquette.Alcove (mono)
open scoped symmDiff

theorem odd_limit (l : Levels) (v : Site n) (x : Seam.Labels n r m → ℝ) :
    x ⬝ᵥ (oddAt pbit v *ᵥ x) ≤
      x ⬝ᵥ ((∑ z : Face r m, ambient (fixture v z) (doubled n r m) (high l)) *ᵥ x) := by
  rw [sum_mulVec,dotProduct_sum]
  have hh (z : Face r m) :
      x ⬝ᵥ (event (fun i : Seam.Labels n r m => oddBit (Seam.tally (fixture v z) i.1.val)) *ᵥ x) ≤
      x ⬝ᵥ (ambient (fixture v z) (doubled n r m) (high l) *ᵥ x) := by
    have ht := event_proj (fun i : Seam.Labels n r m => oddBit (Seam.tally (fixture v z) i.1.val))
    rw [← Seam.ambient_odd] at ht ⊢
    exact subprojection ht (ambient_high _ _ _) (by
      rw [ambient,AlgHom.comp_apply,← map_mul,Seam.tally_high]) x
  refine le_trans ?_ (sum_le_sum (s:=univ) fun z _ => hh z)
  simp only [oddAt,event_sum]
  rw [sum_comm (s:=(univ:Finset (Face r m)))]
  refine sum_le_sum fun i _ => ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (oddbit_total _) (sq_nonneg _)

theorem mild (ht : startTime r m ≤ β) (hb : β*g^2 ≤ hotScale r m) :
    Mild β (g * reachCost r m) := by
  have hp := (start_ge r m).trans ht
  have hβ : 0 ≤ β := by linarith
  refine ⟨hp,?_⟩
  have he := mul_le_mul_of_nonneg_right (start_ge r m) (mul_nonneg hβ (sq_nonneg (g*reachCost r m)))
  linarith only [he,bound_time hb hβ]

theorem odd_small (ht : startTime r m ≤ β) (hb : β*g^2 ≤ hotScale r m)
    {q : ℝ} (hq : 0 ≤ q) (he : β * gap * q ≤ Fintype.card (Face r m) *
      (16 * β * (g*reachCost r m)^2 / gap + 65536 * Real.exp (200 - β * gap / 2))) :
    β * (2 * (g*reachCost r m) * Real.sqrt q) ≤ 1/4 := by
  have hβ := (mild ht hb).nn
  have hh := (mild ht hb).rate
  have hi := bound_time hb hβ
  have h := mul_le_mul_of_nonneg_left (Gibbs.absorb
    (show 0 < gap by norm_num [gap]) (g*reachCost r m) hq) hβ
  have hu : (Fintype.card (Face r m):ℝ) * (65536 * Real.exp (200 - β * gap / 2)) ≤ 1/8 := by
    rw [← neg_sub,Real.exp_neg,← div_eq_mul_inv,← mul_div_assoc,div_le_iff₀ (Real.exp_pos _)]
    rw [show gap = (29:ℝ)/2500 by norm_num [gap]]
    unfold startTime countPlus at ht
    linarith only [ht,Real.add_one_le_exp (β * (29/2500) / 2-200),
      Nat.cast_nonneg (α:=ℝ) (Fintype.card (Face r m))]
  unfold startTime countPlus at hi
  rw [show gap = (29:ℝ)/2500 by norm_num [gap]] at he h hu
  linarith only [he,h,hu,hi,hh,mul_nonneg hβ (sq_nonneg (g*reachCost r m))]

end Alcove
end Mol
end Plaquette
