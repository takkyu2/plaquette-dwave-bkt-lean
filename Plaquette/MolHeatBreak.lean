module

public import Plaquette.MolHeatPressure
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! One strictly positive scaled-temperature threshold, also valid as the hopping tends to zero. -/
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


def countPlus (r m : ℕ) : ℝ := Fintype.card (Face r m) + (1:ℝ)
def startTime (r m : ℕ) := 100000000*countPlus r m
def hotScale (r m : ℕ) := 1 / (startTime r m * (1 + reachCost r m ^ 2))

theorem start_ge (r m : ℕ) : 100000000 ≤ startTime r m := by
  unfold startTime countPlus; linarith [Nat.cast_nonneg (α:=ℝ) (Fintype.card (Face r m))]
theorem hot_pos (r m : ℕ) : 0 < hotScale r m := by
  unfold hotScale startTime countPlus; positivity

theorem hot_small (r m : ℕ) : hotScale r m < 1 := by
  have ht := start_ge r m
  have hh : 0 < startTime r m := by linarith
  rw [hotScale,div_lt_iff₀ (by positivity)]
  linarith [mul_nonneg hh.le (sq_nonneg (reachCost r m))]

theorem bound_time (hb : β*g^2 ≤ hotScale r m) (hβ : 0 ≤ β) :
    startTime r m * (β * (g*reachCost r m)^2) ≤ 1 := by
  have ht : 0 < startTime r m := by linarith [start_ge r m]
  rw [hotScale,le_div_iff₀ (by positivity)] at hb
  linarith [mul_nonneg (mul_nonneg hβ (sq_nonneg g)) ht.le]

theorem cold_part (hb : β*g^2 ≤ hotScale r m) (hβ : 0 ≤ β) (ht : startTime r m ≤ β) :
    meter r m β (g*reachCost r m) ≤ 1/4 := by
  have ho := bound_time hb hβ
  have ha : countPlus r m * (8*β*(g*reachCost r m)^2 / Mol.gap) ≤ 1/8 := by
    rw [show Mol.gap = (29:ℝ)/2500 by norm_num [Mol.gap]]
    unfold startTime at ho
    linarith only [ho]
  have hu : countPlus r m * (32768*Real.exp (-(β*Mol.gap/4))) ≤ 1/8 := by
    rw [Real.exp_neg,← div_eq_mul_inv,← mul_div_assoc,div_le_iff₀ (Real.exp_pos _)]
    have hv := Real.add_one_le_exp (β*Mol.gap/4)
    unfold startTime at ht
    rw [show Mol.gap = (29:ℝ)/2500 by norm_num [Mol.gap]] at hv ⊢
    linarith only [ht,hv,hβ]
  change countPlus r m * debt β _ ≤ _
  rw [debt,mul_add]
  linarith only [ha,hu]

theorem Cheap.hot (h : Cheap P r m c) (hβ : 0 ≤ β)
    (hb : β*P.g^2 ≤ hotScale r m) (n : ℕ) : control (hub P r m c) n none β := by
  rcases le_total β (startTime r m) with ht|ht
  · apply elementary_control _ _ _ hβ
    have hu : β*P.g*reachCost r m ≤ 1 := by
      have he := (mul_le_mul_of_nonneg_right ht
        (mul_nonneg hβ (sq_nonneg (P.g*reachCost r m)))).trans (bound_time hb hβ)
      nlinarith only [he,sq_nonneg (β*P.g*reachCost r m - 1)]
    have hv := mul_le_mul_of_nonneg_left h.budget_bound hβ
    have hr := mul_le_mul_of_nonneg_left (enlarged_le r m) (mul_nonneg hβ h.pos)
    unfold Net.hot
    unfold enlarged at hr
    linarith only [hu,hv,hr,mul_nonneg hβ (budget_nonneg (hub P r m c))]
  exact h.scaled_pressure hβ (cold_part hb hβ ht) n

end Seam
end Mol
end Plaquette
