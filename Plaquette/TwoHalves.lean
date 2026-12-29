module

public import Plaquette.Port
public import Plaquette.Embed
import Mathlib.Tactic.Module
import Mathlib.Tactic.Abel

/-! Physical hopping and density matrices on both halves. -/
@[expose] public section
noncomputable section
open Matrix Finset
open scoped Kronecker
namespace Plaquette
namespace Mirror
open Tensor

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def padR : Sq ι →ₐ[ℝ] Sq (ι × ι) := AlgHom.ofLinearMap
  { toFun := fun A => (1 : Sq ι) ⊗ₖ A
    map_add' := fun _ _ => kronecker_add _ _ _
    map_smul' := fun _ _ => kronecker_smul _ _ _ }
  one_kronecker_one
  (fun A B => by
    change (1 : Sq ι) ⊗ₖ (A * B) = (1 ⊗ₖ A) * (1 ⊗ₖ B)
    rw [← mul_kronecker_mul,mul_one])

variable (e : ι ⊕ ι ≃ κ) (r : Signs ι)

def left : Op ι →ₐ[ℝ] Op κ := (port e r).push.comp (pad (Fock ι))
def right : Op ι →ₐ[ℝ] Op κ := (port e r).push.comp padR

theorem left_hop (i j : ι) :
    left e r (hop order i j) = hop order (e (.inl i)) (e (.inl j)) := by
  rw [hop,hop,← left_up e r,← left_up e r,← Signed.push_transpose,← map_mul]
  change (port e r).push (_ ⊗ₖ 1) = _
  rw [lC,lC,← kroneckerMap_transpose,transpose_one,← mul_kronecker_mul,mul_one,
    transpose_mul,parity_T,← Matrix.mul_assoc,Matrix.mul_assoc _ (parity ι) (parity ι),parity_sq,mul_one]

theorem left_occ (i : ι) : left e r (number i) = number (e (.inl i)) := by
  rw [← occupancy order,← occupancy order]
  exact left_hop e r i i

theorem right_prod (i j : ι) :
    hop order (e (.inr i)) (e (.inr j)) =
      (r.val i * r.val j) • right e r ((create order i)ᵀ * create order j) := by
  rw [hop,← right_up e r,← right_up e r,← Signed.push_transpose,← map_mul,
    rC,rC,← kroneckerMap_transpose,parity_T,transpose_smul,transpose_transpose,
    ← mul_kronecker_mul,parity_sq,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    kronecker_smul,map_smul]
  rfl

theorem right_occ (i : ι) : right e r (number i) = 1 - number (e (.inr i)) := by
  have he := right_prod e r i i
  rw [r.sq,one_smul,vacancy,map_sub,map_one,hop,occupancy] at he
  rw [he]
  abel

theorem right_hop {i j : ι} (h : i ≠ j) :
    right e r (hop order i j) =
      (-(r.val i * r.val j)) • hop order (e (.inr j)) (e (.inr i)) := by
  have he := car_mp order order_injective j i
  rw [ite_eq_right h.symm,add_eq_zero_iff_eq_neg] at he
  rw [right_prod,he,map_neg,smul_smul,neg_mul,mul_comm (r.val j),mul_mul_mul_comm,
    r.sq,r.sq,one_mul,neg_smul,one_smul,neg_neg,hop]

theorem horizontal (i : ι) :
    (port e r).push (create order i ⊗ₖ create order i) =
      r.val i • hop order (e (.inl i)) (e (.inr i)) := by
  rw [hop,← left_up e r,← right_up e r,← Signed.push_transpose,← map_mul,lC,rC,
    ← kroneckerMap_transpose,parity_T,transpose_smul,transpose_transpose,← mul_kronecker_mul,
    one_mul,Matrix.mul_assoc,parity_sq,mul_one,kronecker_smul,map_smul,smul_smul,r.sq,one_smul]

def corrHop (i j : ι) := hop order i j + hop order j i

theorem left_corr (i j : ι) :
    left e r (corrHop i j) = corrHop (e (.inl i)) (e (.inl j)) := by
  rw [corrHop,corrHop,map_add,left_hop,left_hop]

theorem right_corr {i j : ι} (h : i ≠ j) :
    right e r (corrHop i j) =
      (-(r.val i * r.val j)) • corrHop (e (.inr i)) (e (.inr j)) := by
  rw [corrHop,corrHop,map_add,right_hop e r h,right_hop e r h.symm,mul_comm (r.val j),
    smul_add,add_comm]

def hub (i j : ι) := number i + number j - (2:ℝ) • (number i * number j)

theorem left_hub (i j : ι) :
    left e r (hub i j) = hub (e (.inl i)) (e (.inl j)) := by
  simp only [hub,map_add,map_sub,map_smul,map_mul,left_occ]

theorem right_hub (i j : ι) :
    right e r (hub i j) = hub (e (.inr i)) (e (.inr j)) := by
  simp only [hub,map_add,map_sub,map_smul,map_mul,right_occ,mul_sub,sub_mul,one_mul,mul_one]
  module

end Mirror
end Plaquette
