module

public import Plaquette.BandSource
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Two norm identities. The CAR fix the sum of weights for the two
relative hopping signs. The low harmonics see a smaller part of it. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Local
open Tensor

theorem particle_car (a : Bool) (i j : Orb) :
    particle a false i ⬝ᵥ particle a false j + particle a true i ⬝ᵥ particle a true j =
      if i = j then 1 else 0 := by
  let x := state center a
  have he := car_mp Fin.val Fin.val_injective i j
  have h := congrArg (fun X => x ⬝ᵥ (X *ᵥ x)) he
  simp only [add_mulVec,dotProduct_add,← mulVec_mulVec] at h
  have hf (Y : Op Orb) (z : Vec) : x ⬝ᵥ (Y *ᵥ z) = (Yᵀ *ᵥ x) ⬝ᵥ z := by
    rw [dotProduct_mulVec,mulVec_transpose]
  rw [hf,hf (create Fin.val j),transpose_transpose,
    dotProduct_comm ((create Fin.val j)ᵀ *ᵥ x)] at h
  change particle a false i ⬝ᵥ particle a false j + particle a true i ⬝ᵥ particle a true j =
    x ⬝ᵥ ((if i = j then (1:Op Orb) else 0) *ᵥ x) at h
  rw [h]
  split <;> simp [x,norm_state]

theorem channels_total (v : Labels) :
    br (parallel v) (parallel v) + br (opposite v) (opposite v) = 8 := by
  rw [parallel,opposite,sent_norm,sent_norm]
  simp only [Bool.not_false,Bool.not_true,directed,br_sum,sum_br,br_tensor,
    ← sum_add_distrib]
  have ht : ∑ i : Orb, ∑ j : Orb, (if i = j then (1 : ℝ) else 0) = 8 :=
    by simp [Orb]
  refine Eq.trans ?_ ht
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have he (u v w z : ℝ) (hu : u + v = if i = j then 1 else 0)
      (hw : w + z = if i = j then 1 else 0) :
      v*w+u*z+(v*z+u*w) = if i = j then 1 else 0 := by
    rw [show v*w+u*z+(v*z+u*w) = (u+v)*(w+z) by ring,hu,hw]
    split <;> simp
  refine he _ _ _ _ ?_ ?_ <;> simp only [particle_car,eq_comm (a := j)]

theorem opposite_bound (v : Labels) : br (opposite v) (opposite v) ≤ 8 :=
  le_trans (le_add_of_nonneg_left (br_nonneg _)) (channels_total v).le

def firstSlot (s k : Bool) : Orb := slot (if k then 1 else 0) s
def lastSlot (s k : Bool) : Orb := slot (if k then 3 else 2) s

def phi (a s k : Bool) : Vec := particle a a (firstSlot s k) - particle a a (lastSlot s k)

theorem phi_eq (x : Vec) (a s k : Bool) :
    x ⬝ᵥ phi a s k =
      component (kE k) (emit a x (state center a) s) := by
  cases k <;> simp [phi,particle,firstSlot,lastSlot,emit,component,kE,
    Fin.sum_univ_succ,sub_eq_add_neg]

theorem stripe_diff (p q r : ℝ) (s k t j : Bool) :
    stripe p q r (firstSlot s k) (firstSlot t j) -
      stripe p q r (firstSlot s k) (lastSlot t j) -
    (stripe p q r (lastSlot s k) (firstSlot t j) -
      stripe p q r (lastSlot s k) (lastSlot t j)) =
      if s = t ∧ k = j then 2*(p-r) else 0 := by
  cases s <;> cases k <;> cases t <;> cases j <;>
    norm_num [stripe,firstSlot,lastSlot,slot] <;> ring

def phiWeight (a : Bool) :=
  if a then (1:ℝ) else (3*sLen center + longS center)/(2*sLen center)

theorem phi_weight (a s k t j : Bool) :
    phi a s k ⬝ᵥ phi a t j = if s = t ∧ k = j then phiWeight a else 0 := by
  cases a
  · have hp := sLen_pos center
    simp only [phi,particle,act1,state,Bool.false_eq_true,ite_false,sUnit,mulVec_smul,
      ← smul_sub]
    rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,← mul_assoc,← sq,
      inv_pow,Real.sq_sqrt (by positivity : 0 ≤ 4*sLen center),sub_dotProduct,
      dotProduct_sub,dotProduct_sub,valsA,valsA,valsA,valsA,stripe_diff]
    split <;> simp [phiWeight]
    field_simp
    ring
  · have hp := bLen_pos center
    simp only [phi,particle,act1,state,ite_true,bUnit,mulVec_smul,← smul_sub]
    rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,← mul_assoc,← sq,
      inv_pow,Real.sq_sqrt (by positivity : 0 ≤ 4*bLen center),sub_dotProduct,
      dotProduct_sub,dotProduct_sub,valbD,valbD,valbD,valbD,stripe_diff]
    split <;> simp [phiWeight]
    field_simp
    norm_num

theorem phi_cap : 0 ≤ phiWeight false ∧ phiWeight false ≤ 2 := by
  obtain ⟨ha,_,_,_,hc,hC⟩ := tuneS
  simp only [phiWeight,Bool.false_eq_true,ite_false]
  rw [div_le_iff₀ (by linarith : 0 < 2*sLen center)]
  exact ⟨div_nonneg (by linarith) (by linarith),by linarith⟩

end Local
end Plaquette
