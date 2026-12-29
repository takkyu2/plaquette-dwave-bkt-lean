module

public import Plaquette.OpticJoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp

/-! Multiplication of arbitrary two-label time histories, including the shuffle sign. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Surface
open Matrix Tensor Mirror
open scoped Kronecker Matrix.Norms.Operator
open Plaquette.Lattice Plaquette.Lattice.Time Mol.Optic
open NormedSpace Filter Topology
set_option synthInstance.maxSize 4096
variable {κ : Type} [Fintype κ] [DecidableEq κ]

abbrev Two (κ : Type) := Table κ Bool

def productRight (Y : Two κ) : Two κ →ₗ[ℝ] Two κ where
  toFun X s := if s = ∅ then X ∅ * Y ∅ else
    if s = univ then X ∅ * Y univ + X univ * Y ∅ + X {false} * Y {true} - X {true} * Y {false}
    else X ∅ * Y s + X s * Y ∅
  map_add' := by
    intros;funext s;simp only [Pi.add_apply,add_mul];split_ifs <;> abel
  map_smul' := by
    intros;funext s;simp only [Pi.smul_apply,RingHom.id_apply,Matrix.smul_mul]
    split_ifs <;> simp only [smul_add,smul_sub]

omit [Fintype κ] [DecidableEq κ] in
theorem cases_bool (s : Fock Bool) : s = ∅ ∨ s = {true} ∨ s = {false} ∨ s = univ := by
  revert s;decide

variable (X Y : Two κ)

theorem pr_none : productRight Y X ∅ = X ∅ * Y ∅ := rfl
theorem pr_one (b : Bool) : productRight Y X {b} = X ∅ * Y {b} + X {b} * Y ∅ := by
  cases b <;> rfl
theorem pr_two : productRight Y X univ =
    X ∅ * Y univ + X univ * Y ∅ + X {false} * Y {true} - X {true} * Y {false} := rfl

theorem product_origin : productRight Y (origin κ Bool) = Y := by
  funext s
  rcases cases_bool s with h|h|h|h <;> subst s <;>
    simp only [pr_none,pr_one,pr_two,origin,ite_true,singleton_ne_empty,ite_false,
      univ_nonempty.ne_empty,zero_mul,one_mul,add_zero,sub_zero]

variable (K : Sq κ) (F : Bool → Sq κ)

theorem drive_null : driving K Bool.toNat F X ∅ = K * X ∅ := by rw [drive,sum_empty,add_zero]
theorem drive_one (b : Bool) :
    driving K Bool.toNat F X {b} = K * X {b} + F b * X ∅ := by
  have hh : signAt Bool.toNat b {b} = 1 := by simp [Wedge.sign_eq,Wedge.flip]
  rw [drive,sum_singleton,hh,one_smul,erase_singleton]
theorem drive_two : driving K Bool.toNat F X univ =
    K * X univ + (F false * X {true} - F true * X {false}) := by
  have h₀ : signAt Bool.toNat false univ = 1 := by norm_num [Wedge.sign_eq,Fintype.prod_bool,Wedge.flip]
  have h₁ : signAt Bool.toNat true univ = -1 := by norm_num [Wedge.sign_eq,Fintype.prod_bool,Wedge.flip]
  rw [drive,Fintype.sum_bool,h₀,h₁,neg_one_smul,one_smul,
    show (univ : Fock Bool).erase false = {true} by decide,
    show (univ : Fock Bool).erase true = {false} by decide,sub_eq_add_neg,add_comm (-_)]

variable [Nonempty κ]
theorem bool_flow : integrate (driving K Bool.toNat F) Y =
    productRight Y (block K Bool.toNat F) := by
  have h (W : Two κ) : productRight Y (driving K Bool.toNat F W) =
      driving K Bool.toNat F (productRight Y W) := by
    funext s
    rcases cases_bool s with he|he|he|he <;> subst s <;>
      simp only [pr_one,pr_two,pr_none,drive_two,drive_one,drive_null,mul_add,add_mul,mul_sub,
        sub_mul,Matrix.mul_assoc] <;> abel
  have he := exp_range _ _ _ (LinearMap.continuous_of_finiteDimensional _) h (origin κ Bool)
  rw [product_origin] at he
  exact he.symm

end Surface
end Plaquette
