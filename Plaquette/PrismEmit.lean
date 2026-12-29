module

public import Plaquette.PrismFinite
public import Plaquette.PrismResolve
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! Hopping out of a pair of ground states. The two factors each lie above the full gap. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Seven
open Tensor Matrix
namespace Prism

def orbitalAt (r j : Bool) := if r then !j else j

def bitPair (x y : Vec) (r a f c j b : Bool) :=
  (ε c / 2) • vecMulVec (leg x y a c j b) (leg x y f (!c) (orbitalAt r j) b)

def emit (x y : Vec) (r a f : Bool) := ∑ c, ∑ j, ∑ b, bitPair x y r a f c j b

variable {U d μ t α E : ℝ} {x y : Vec}
    (u : Verified (h U d μ t α) x y E)
include u

theorem perpendicular {v : Vec} {l : ℝ} (e : energy (h U d μ t α) E *ᵥ v = l • v)
    (hl : l < 0.0116) {z : Vec} (sx : x ⬝ᵥ z = 0) (sy : y ⬝ᵥ z = 0) : v ⬝ᵥ z = 0 := by
  let w := v - (x ⬝ᵥ v) • x - (y ⬝ᵥ v) • y
  have ox : x ⬝ᵥ w = 0 := by
    simp [w,dotProduct_sub,dotProduct_smul,u.six.unit,
      charge_orth u.six.charge u.eight.charge (by norm_num)]
  have oy : y ⬝ᵥ w = 0 := by
    simp [w,dotProduct_sub,dotProduct_smul,u.eight.unit,
      charge_orth u.eight.charge u.six.charge (by norm_num)]
  have g := u.toCouple.gap w ox oy
  have k : 0.0116 * (w ⬝ᵥ w) ≤ w ⬝ᵥ (energy (h U d μ t α) E *ᵥ w) := by
    conv_rhs => rw [energy,sub_mulVec,smul_mulVec,one_mulVec,dotProduct_sub,dotProduct_smul,smul_eq_mul]
    linarith only [g]
  have tx : energy (h U d μ t α) E *ᵥ x = 0 := by
    rw [energy,sub_mulVec,smul_mulVec,one_mulVec,u.six.eigen,sub_self]
  have ty : energy (h U d μ t α) E *ᵥ y = 0 := by
    rw [energy,sub_mulVec,smul_mulVec,one_mulVec,u.eight.eigen,sub_self]
  have ew : energy (h U d μ t α) E *ᵥ w = l • v := by
    unfold w
    rw [mulVec_sub,mulVec_sub,mulVec_smul,mulVec_smul,tx,ty,smul_zero,smul_zero,sub_zero,
      sub_zero,e]
  have vw : w ⬝ᵥ w = w ⬝ᵥ v := by
    conv_lhs => rhs;unfold w
    rw [dotProduct_sub,dotProduct_sub,dotProduct_smul,dotProduct_smul,dotProduct_comm w x,
      dotProduct_comm w y,ox,oy,smul_zero,smul_zero,sub_zero,sub_zero]
  rw [ew,dotProduct_smul,smul_eq_mul,← vw] at k
  have d : w = 0 := by
    apply dotProduct_self_eq_zero.mp
    exact le_antisymm (nonpos_of_mul_nonpos_right (by linarith only [k] :
      (0.0116-l) * (w ⬝ᵥ w) ≤ 0) (sub_pos.mpr hl)) (quad_self _)
  have j : w ⬝ᵥ z = 0 := by rw [d,zero_dotProduct]
  simpa [w,sub_dotProduct,smul_dotProduct,sx,sy] using j

theorem high_bit (r a f c j b : Bool) :
    Above (clean_of u).symm (bitPair x y r a f c j b) 0.0232 := by
  unfold bitPair
  apply Above.smul
  intro i k g
  unfold omega at g
  rw [fourier_apply,br_tensor]
  have m (l) (e : level (clean_of u).symm l < 0.0116) (s q d : Bool) :
      mode (clean_of u).symm l ⬝ᵥ leg x y s q d b = 0 :=
    perpendicular u (mode_eigen _ _) e (leg_odd u s q d b false) (leg_odd u s q d b true)
  by_cases n : level (clean_of u).symm i < 0.0116
  · rw [m i n,zero_mul]
  · rw [m k (by linarith only [n,g]),mul_zero]

theorem high (r a f : Bool) : Above (clean_of u).symm (emit x y r a f) 0.0232 := by
  intro i k g
  simp only [emit,fourier_apply,sum_br]
  refine sum_eq_zero fun c _ => sum_eq_zero fun j _ => sum_eq_zero fun b _ => ?_
  rw [← fourier_apply]
  exact high_bit u r a f c j b i k g

end Prism

end Seven
end Plaquette
