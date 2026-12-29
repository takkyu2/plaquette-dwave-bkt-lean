module

public import Plaquette.MolGround
public import Plaquette.MolOdd
public import Plaquette.Axial
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Exact number commutators and the corner-pair compression between charges six and eight. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open scoped Plaquette.Seven
open Tensor Matrix

open Plaquette.Lattice
def polarity (s : Bool) : ℝ := if s then -1 else 1
def ones : Orb → ℝ := fun _ => 1
theorem sum_one : Seven.total = charge ones := by
  funext i; simp [charge,ones,Seven.total]

theorem bracket {A : Op Orb} {z : ℝ} (h : Shift Seven.total A z) :
    numberOp * A = A * numberOp + z • A := by
  ext s t
  rw [numberOp,Matrix.add_apply,diagonal_mul,mul_diagonal,Matrix.smul_apply,smul_eq_mul]
  by_cases w : A s t = 0
  · simp [w]
  rw [← h _ _ w]
  ring

theorem count_act (t : Bool) (i : Orb) :
    lie numberOp (act1 t i) = polarity t • act1 t i := by
  have g : Shift Seven.total (C i) 1 := by rw [sum_one];exact create_shift Fin.val ones i
  cases t
  · rw [lie,act1,polarity,ite_eq_right Bool.false_ne_true,ite_eq_right Bool.false_ne_true,
      bracket g,add_sub_cancel_left]
  · rw [lie,act1,polarity,ite_eq_left rfl,ite_eq_left rfl,bracket g.transpose,add_sub_cancel_left]

theorem pair_charge (l : Levels) (a : Bool) :
    numberOp *ᵥ (pairD *ᵥ state l a) = (count a + 2) • (pairD *ᵥ state l a) := by
  have d : Shift Seven.total pairD 2 := by
    rw [sum_one,pairD,Seven.pairD,show (2:ℝ)=2*1 by norm_num]
    exact D_shift Fin.val (fun _ _ => rfl)
  rw [mulVec_mulVec,bracket d,add_mulVec,← mulVec_mulVec,number_ket,mulVec_smul,
    smul_mulVec,add_smul]

theorem compressed_d (l : Levels) :
    low l * pairD * low l = m0 l • vecMulVec (bUnit l) (sUnit l) := by
  have s : sUnit l ⬝ᵥ (pairD *ᵥ sUnit l) = 0 :=
    Seven.charge_orth (s_charge l) (pair_charge l false) (by norm_num [count])
  have t : sUnit l ⬝ᵥ (pairD *ᵥ bUnit l) = 0 :=
    Seven.charge_orth (s_charge l) (pair_charge l true) (by norm_num [count])
  have u : bUnit l ⬝ᵥ (pairD *ᵥ bUnit l) = 0 :=
    Seven.charge_orth (b_charge l) (pair_charge l true) (by norm_num [count])
  rw [Matrix.mul_assoc,low,mul_add,mul_vecMulVec,mul_vecMulVec]
  simp only [add_mul,mul_add,vecMulVec_mul_vecMulVec,s,t,u,vecMulVec_smul,vecMulVec_zero,
    zero_smul,add_zero,zero_add,m0]

end Mol
end Plaquette
