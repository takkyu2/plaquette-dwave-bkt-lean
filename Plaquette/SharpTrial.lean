module

public import Plaquette.TunedNumbers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A sharper lower bound for the exchange at mu = 1. The vector is
used only in the variational principle, not as an exact eigenvector. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Local
open Tensor

def waveT : Five := ![204298,210487,146763,125501,-8730]

theorem massT : mass waveT = 1000003001756 := by
  norm_num [mass,waveT,dotProduct,coords,gE,Fin.sum_univ_succ]

theorem massT_pos : 0 < mass waveT := by rw [massT]; norm_num

theorem costT (l : Levels) (U d : ℝ) :
    cost l U d waveT = -3844237956160 + 321931819432*U - 975808281468*d +
      1000003001756*(l.X+l.Y)/2 := by
  unfold cost
  erw [quad5]
  simp [coords,waveT,gE,Band.coe,band57,off]
  ring

theorem costT_bound : cost center 2 tuned waveT ≤ 0.025662 * mass waveT := by
  rw [costT,massT]
  simp only [center]
  linarith [root2.2,tune.1]

theorem ampST : 1.3929 * Real.sqrt (mass waveT) ≤ aS center (coords waveT) := by
  have e (l : Levels) : aS l (coords waveT) =
      (Real.sqrt (4*sLen l))⁻¹ * (1191564*l.a+1411540*l.c+2953580) := by
    unfold aS
    congr 1
    norm_num [coords,gE,waveT]
    ring
  obtain ⟨ha,hA,hc,hC⟩ := tuneSC
  rw [e,massT]
  apply lower_sqrt (mul_pos (by norm_num) (sLen_pos _)) (by norm_num) (by linarith) (by norm_num)
  have he : 1191564*0.771236+1411540*1.025639+2953580 ≤
      1191564*center.a+1411540*center.c+2953580 := by linarith
  linarith only [tuneS.2.1,pow_le_pow_left₀ (by norm_num) he 2]

theorem ampBT : 0.9894 * Real.sqrt (mass waveT) ≤ aB center (coords waveT) := by
  have e (l : Levels) : aB l (coords waveT) =
      (Real.sqrt (4*bLen l))⁻¹ * (2451576*l.p+502004*l.r+2603104) := by
    unfold aB
    congr 1
    norm_num [coords,gE,waveT]
    ring
  obtain ⟨ha,hA,hc,hC⟩ := tuneBR
  rw [e,massT]
  apply lower_sqrt (mul_pos (by norm_num) (bLen_pos _)) (by norm_num) (by linarith) (by norm_num)
  have he : 2451576*1.41421356+502004*0.58578643+2603104 ≤
      2451576*center.p+502004*center.r+2603104 := by linarith
  linarith only [tuneB.2.1,pow_le_pow_left₀ (by norm_num) he 2]

theorem ampTB : 1.37813 * mass waveT ≤ aS center (coords waveT) * aB center (coords waveT) := by
  have hu := mul_le_mul ampST ampBT (by positivity)
    ((by positivity : 0 ≤ 1.3929 * Real.sqrt (mass waveT)).trans ampST)
  linarith only [hu,Real.sq_sqrt massT_pos.le,massT_pos]

theorem center_boundPlus : 74 ≤ Bplus center 2 tuned := by
  have hp := center_matches.aboveSB
  have hs : Above (sym center 2 tuned) (symSrc center) (gap+gap) := above_sub hp hp.transpose
  have he := variational center_matches.nonneg hs (by norm_num [gap])
    ((26.85/mass waveT) • pairTrial waveT)
  rw [br_smul,scalar_joint,trial_overlap,trial_cost] at he
  unfold Bplus
  apply le_div_iff₀ (by norm_num : (0:ℝ) < 2) |>.mpr
  refine le_trans ?_ he
  have hm := massT_pos
  field_simp
  linarith only [costT_bound,ampTB,hm]

theorem center_J : 73.6 < J center 2 tuned := by
  unfold J
  linarith [center_boundPlus,center_matches.boundMinus.2]

end Local
end Plaquette
