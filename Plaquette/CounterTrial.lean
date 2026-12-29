module

public import Plaquette.Bridge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! The mixed-polarity variational state has equal three-electron
wave functions at both ends. Its sign comes from the real particle-hole map. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Local
open Tensor


def twins (s k : Bool) := vecMulVec (wave waveT s k) (wave waveT s k)
def twinTrial := ∑ s, ∑ k, twins s k

theorem twins_cost (s k t j : Bool) :
    br (twins s k) (joint exactH (twins t j)) =
      if s = t ∧ k = j then 2*mass waveT * cost center 2 tuned waveT else 0 := by
  simp only [twins,exactH,joint_rank,add_br,br_tensor,wave_inner]
  by_cases h : s = t ∧ k = j
  · obtain ⟨rfl,rfl⟩ := h
    simp [wave_energy]
    ring
  · simp [h]

theorem twinTrial_cost :
    br twinTrial (joint exactH twinTrial) = 8*mass waveT * cost center 2 tuned waveT := by
  simp only [twinTrial,br_sum]
  simp only [joint_sum,sum_br,twins_cost]
  simp
  ring

theorem raised_overlap (x : Vec) (a s k : Bool) :
    (x ⬝ᵥ phi a s k)^2/2 ≤ br (vecMulVec x x) (directed a a a a) := by
  have he : firstSlot s k ≠ lastSlot s k := by cases s <;> cases k <;> decide
  simp only [directed,sum_br,br_tensor,phi,dotProduct_sub]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (subset_univ ({firstSlot s k,lastSlot s k} : Finset Orb))
    (fun _ _ _ => mul_self_nonneg _))
  rw [sum_pair he]
  nlinarith [sq_nonneg (x ⬝ᵥ particle a a (firstSlot s k) + x ⬝ᵥ particle a a (lastSlot s k))]

theorem twins_zero (s k a : Bool) :
    br (twins s k) (directed a a (!a) (!a)) = 0 := by
  have he : electrons.mat * twins s k = (3:ℝ) • twins s k := by
    rw [twins,mul_vecMulVec,wave_count,smul_vecMulVec]
  exact left_orth he (directed_left _ _ _ _) (by cases a <;> norm_num [chart])

theorem phiS_trial (s k : Bool) :
    wave waveT s k ⬝ᵥ phi false s k = polarity s * aS center (coords waveT) := by
  rw [phi_eq]
  change component _ (S center _ s) = _
  rw [eS,profile_wave,ite_eq_left ⟨rfl,rfl⟩]

theorem phiB_trial (s k : Bool) :
    wave waveT s k ⬝ᵥ phi true (!s) (!k) = -aB center (coords waveT) := by
  rw [phi_eq]
  change component _ (B center _ (!s)) = _
  rw [eB,Bool.not_not,Bool.not_not,profile_wave,ite_eq_left ⟨rfl,rfl⟩]

def twinSource := opposite (true,true) - opposite (false,false)

theorem twins_overlap (s k : Bool) :
    1.459 * mass waveT ≤ br (twins s k) twinSource := by
  have hs := raised_overlap (wave waveT s k) false s k
  have hb := raised_overlap (wave waveT s k) true (!s) (!k)
  rw [phiS_trial,mul_pow,show polarity s ^ 2 = 1 by cases s <;> norm_num [polarity],one_mul] at hs
  rw [phiB_trial,neg_sq] at hb
  have h := pow_le_pow_left₀ (by positivity) ampST 2
  have hh := pow_le_pow_left₀ (by positivity) ampBT 2
  rw [mul_pow,Real.sq_sqrt massT_pos.le] at h hh
  rw [twinSource,opposite,opposite,sent,sent,sub_br,sub_br,sub_br]
  simp only [Bool.not_false,Bool.not_true]
  have e := twins_zero s k false
  have f := twins_zero s k true
  simp only [Bool.not_false,Bool.not_true] at e f
  rw [e,f,twins]
  linarith only [h,hh,hs,hb,massT_pos]

theorem via_oriented :
    165 ≤ via (false,false) (false,false) + via (true,true) (true,true) -
      2*via (false,false) (true,true) := by
  have ht : 5.836 * mass waveT ≤ br twinTrial twinSource := by
    simp only [twinTrial,br_add,Fintype.sum_bool]
    linarith only [twins_overlap false false,twins_overlap false true,
      twins_overlap true false,twins_overlap true true]
  have hh : Above exactSym twinSource (edgeGap+edgeGap) :=
    above_sub (sent_band _ _ _) (sent_band _ _ _)
  have he := variational center_matches.nonneg hh (by norm_num [edgeGap])
    ((28.4 / mass waveT) • twinTrial)
  rw [br_smul,scalar_joint,twinTrial_cost] at he
  have hm := massT_pos
  have h : 165 ≤ resol exactSym twinSource twinSource := by
    refine le_trans ?_ he
    field_simp
    linarith only [ht,costT_bound,hm]
  rw [twinSource,resol_sub,sub_resol,sub_resol,resol_swap exactSym (opposite (true,true))
    (opposite (false,false))] at h
  unfold via
  linarith only [h]

end Local
end Plaquette
