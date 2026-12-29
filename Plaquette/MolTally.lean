module

public import Plaquette.MolHalfDebit
public import Plaquette.MolGridH
public import Plaquette.Tally
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! An odd number of fermions lies in the high-energy space, even inside an arbitrary Fock embedding. -/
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

variable {ι : Type} [Fintype ι] [DecidableEq ι] (v : Orb ↪ ι)

def tally (s : Fock ι) : ℕ := ∑ i : Orb, if v i ∈ s then 1 else 0

theorem tally_number (b : Bool) : (install v b).atSite numberOp =
    Matrix.diagonal (fun s => (tally v s:ℝ)) := by
  have he (i : Orb) : (install v b).atSite (number i) = number (v i) := by
    rw [← occupancy Fin.val,map_mul,Rep.tr,installed,occupancy]
  rw [occ_sum,map_sum]
  simp only [occ,map_add,he]
  ext s t
  rw [Matrix.sum_apply]
  by_cases h : s = t
  · subst t
    simp only [tally,number,Matrix.add_apply,Matrix.diagonal_apply,Nat.cast_sum,Nat.cast_ite,
      Nat.cast_one,Nat.cast_zero]
    rw [← Equiv.sum_comp slotMap (fun i => if v i ∈ s then (1:ℝ) else 0),Fintype.sum_prod_type]
    simp [slotMap,Function.uncurry,add_comm]
    rfl
  simp [number,diagonal_apply_ne _ h]

theorem tally_even (b : Bool) (ξ : Vec) (k : ℕ) (hk : oddBit k = false)
    (hξ : numberOp *ᵥ ξ = (k:ℝ) • ξ) :
    event (fun s => oddBit (tally v s)) * (install v b).atSite (vecMulVec ξ ξ) = 0 := by
  let A := (install v b).atSite (vecMulVec ξ ξ)
  have ht : Matrix.diagonal (fun s => (tally v s:ℝ)) * A = (k:ℝ) • A := by
    rw [← tally_number v b]
    dsimp only [A]
    rw [← map_mul,mul_vecMulVec,hξ,smul_vecMulVec,map_smul]
  ext s t
  rw [event,diagonal_mul,Matrix.zero_apply]
  by_cases hx : A s t = 0
  · exact mul_eq_zero_of_right _ hx
  have hv := congrFun (congrFun ht s) t
  rw [diagonal_mul,Matrix.smul_apply,smul_eq_mul] at hv
  have hv' := Nat.cast_injective (R:=ℝ) (mul_right_cancel₀ hx hv)
  simp [hv',hk,test]

theorem tally_high (b : Bool) (l : Levels) :
    event (fun s => oddBit (tally v s)) * (install v b).atSite (high l) =
      event (fun s => oddBit (tally v s)) := by
  rw [high,low,map_sub,map_one,map_add,mul_sub,mul_one,mul_add,
    tally_even v b _ 6 (by decide) (by simpa using s_charge l),
    tally_even v b _ 8 (by decide) (by simpa using b_charge l),add_zero,sub_zero]

end Seam
end Mol
end Plaquette
