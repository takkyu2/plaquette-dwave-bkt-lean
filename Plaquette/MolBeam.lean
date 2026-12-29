module

public import Plaquette.MolOdd
public import Plaquette.PrismEmit
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Physical orbital indices are first moved to the local frame of each orientation. The factor one half accounts for both normalizations. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open scoped Plaquette.Seven
open Tensor Matrix

open scoped Matrix.Norms.L2Operator
open Plaquette.Lattice (product_le minus_cap sum_norm turn_mul)
open Seven.Prism (orbitalAt)
variable {κ : Type} [Fintype κ] [DecidableEq κ]
variable (L R : Rep κ)
abbrev Channel := Bool × Bool

def field (i : Channel) (t : Bool) := arm (orbitalAt L.side i.1) i.2 t

def shaft (i : Channel) (t u : Bool) :=
  (1/2:ℝ) • (L.atSite (field L i t) * R.atSite (field R i u))
def beam := ∑ i, (shaft L R i true false - shaft L R i false true)

theorem shaft_far {E : Rep κ} (hl : Apart E L) (hr : Apart E R)
    (i : Channel) (t u : Bool) (X : Op Orb) : Commute (E.atSite X) (shaft L R i t u) := by
  rw [shaft]
  apply Commute.smul_right
  apply Commute.symm
  exact E.comm (fun j v => (turn_mul (twisted hl j v _ _ _) (twisted hr j v _ _ _)).symm) _

theorem beam_far {E : Rep κ} (hl : Apart E L) (hr : Apart E R)
    (X : Op Orb) : Commute (E.atSite X) (beam L R) :=
  Commute.sum_right _ _ _ fun _ _ =>
    (shaft_far L R hl hr _ _ _ X).sub_right (shaft_far L R hl hr _ _ _ X)

theorem short_beam : ‖beam L R‖ ≤ 16 := by
  have he (t u i) : ‖shaft L R i t u‖ ≤ 2 := by
    rw [shaft,norm_smul,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (product_le (arm_cost ..) (arm_cost ..)) (abs_nonneg _)).trans
      (by norm_num)
  exact (sum_norm (fun i => minus_cap (he true false i) (he false true i))).trans
    (by norm_num [Channel])

variable {L R} (h : Apart L R)
include h

theorem shaft_rev (i : Channel) (t u : Bool) : shaft R L i u t = -shaft L R i t u := by
  rw [shaft,shaft,field,field,twisted₂ h.symm,smul_neg]

theorem beam_rev : beam R L = beam L R := by
  exact sum_congr rfl fun i _ => by rw [shaft_rev h,shaft_rev h,neg_sub_neg]

theorem shaft_tr (i : Channel) (t u : Bool) : (shaft L R i t u)ᵀ = -shaft L R i (!t) (!u) := by
  rw [shaft,shaft,transpose_smul,transpose_mul,← L.tr,← R.tr,field,field,arm_tr,arm_tr,
    twisted₂ h.symm,smul_neg]
  rfl

theorem beam_sym : (beam L R).IsSymm := by
  rw [IsSymm,beam,transpose_sum]
  exact sum_congr rfl fun i _ => by rw [transpose_sub,shaft_tr h,shaft_tr h,neg_sub_neg];rfl

end Mol
end Plaquette
