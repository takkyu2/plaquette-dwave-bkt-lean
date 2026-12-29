module

public import Plaquette.MolPlace
public import Plaquette.PrismOdd
public import Plaquette.OpSize
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Unnormalized odd orbitals and the exact bound for the corner pair in every representation. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open scoped Plaquette.Seven
open Tensor Matrix

open scoped Matrix.Norms.L2Operator
open Plaquette.Lattice (short gram_norm norm_tr product_le minus_cap plus_cap sum_norm turn_mul)
open Seven.Prism (tip F raise_eq)
variable {κ : Type} [Fintype κ] [DecidableEq κ]
theorem short_number (i : Orb) : Projection (number i) where
  symm := diagonal_transpose _
  idem := by
    rw [number,diagonal_mul_diagonal]
    congr 1; funext j; split <;> simp

theorem short_creation (E : Rep κ) (t : Bool) (i : Orb) :
    ‖E.atSite (act1 t i)‖ ≤ 1 := by
  have he := short (E.proj (short_number i).compl)
  rw [← vacancy Fin.val,map_mul,E.tr,gram_norm] at he
  have hu : ‖E.atSite (create Fin.val i)‖ ≤ 1 := by nlinarith
  cases t
  · exact hu
  · rw [act1,ite_eq_left rfl,E.tr,norm_tr]; exact hu


def arm (j b t : Bool) := if t then (F j b)ᵀ else F j b
def pinEnd (j b v : Bool) := Seven.slot (Seven.Prism.tip j v) b
theorem arm_eq (j b t : Bool) :
    arm j b t = act1 t (pinEnd j b false) - act1 t (pinEnd j b true) := by
  cases t <;> simp [arm,raise_eq,act1,C,pinEnd]
theorem arm_tr (j b t : Bool) : (arm j b t)ᵀ = arm j b (!t) := by
  cases t <;> simp [arm]

theorem arm_cost (E : Rep κ) (j b t : Bool) : ‖E.atSite (arm j b t)‖ ≤ 2 := by
  rw [arm_eq,map_sub]
  exact (minus_cap (short_creation ..) (short_creation ..)).trans (by norm_num)

theorem Rep.pairD_cap (E : Rep κ) : ‖E.atSite Seven.pairD‖ ≤ 1 := by
  have g (j b : Bool) : ‖E.atSite (F j b)‖ ≤ 2 := arm_cost E j b false
  rw [Seven.Prism.odd_form,map_smul,map_add,map_mul,map_mul,norm_smul,Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left (plus_cap (product_le (g ..) (g ..)) (product_le (g ..) (g ..)))
    (abs_nonneg _)).trans (by norm_num)

theorem twisted {L R : Rep κ} (h : Apart L R) (i : Orb) (t j b u : Bool) :
    L.atSite (act1 t i) * R.atSite (arm j b u) = -(R.atSite (arm j b u) * L.atSite (act1 t i)) := by
  rw [arm_eq,map_sub,mul_sub,sub_mul,h,h]
  abel

theorem twisted₂ {L R : Rep κ} (h : Apart L R) (i a t j b u : Bool) :
    L.atSite (arm i a t) * R.atSite (arm j b u) =
      -(R.atSite (arm j b u) * L.atSite (arm i a t)) := by
  rw [arm_eq i,map_sub,sub_mul,mul_sub,twisted h,twisted h]
  abel

end Mol
end Plaquette
