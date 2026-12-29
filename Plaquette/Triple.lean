module

public import Plaquette.TrialHeat
public import Plaquette.CounterTrial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The three-particle variational vector and the two optically active states. -/
@[expose] public section
noncomputable section
open Matrix Finset NormedSpace
namespace Plaquette
open scoped Matrix.Norms.L2Operator
namespace Lattice
open Tensor Local


namespace Time


theorem number_orth {x y : Vec} {m n : ℝ}
    (hx : electrons.mat *ᵥ x = m • x) (hy : electrons.mat *ᵥ y = n • y) (hn : m ≠ n) :
    x ⬝ᵥ y = 0 := by
  have hh : x ⬝ᵥ (electrons.mat *ᵥ y) = (electrons.mat *ᵥ x) ⬝ᵥ y := by
    rw [dotProduct_mulVec,← mulVec_transpose,number_sym.eq]
  rw [hx,hy,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul] at hh
  exact (mul_eq_zero.mp (show (m-n)*(x ⬝ᵥ y) = 0 by linarith only [hh])).resolve_left
    (sub_ne_zero.mpr hn)

theorem three_out {x : Vec} (hx : electrons.mat *ᵥ x = (3:ℝ) • x) : sieve *ᵥ x = 0 := by
  rw [low_act,project,number_orth (s_charge _) hx (by norm_num),
    number_orth (b_charge _) hx (by norm_num),zero_smul,zero_smul,add_zero]

def threeWave (s k : Bool) := (Real.sqrt (mass waveT))⁻¹ • wave waveT s k
def inputS (s k : Bool) := polarity s • phi false s k
def outputB (s k : Bool) := -phi true (!s) (!k)
def lifted := exactH + edgeGap • sieve

theorem lifted_sym : lifted.IsSymm := exactSym.add ((low_proj _).symm.smul _)

theorem lifted_min (x : Vec) : edgeGap * (x ⬝ᵥ x) ≤ x ⬝ᵥ (lifted *ᵥ x) := by
  rw [lifted,add_mulVec,smul_mulVec,dotProduct_add,dotProduct_smul,smul_eq_mul,low_act]
  linarith only [center_gap x]

theorem three_norm (s k : Bool) : threeWave s k ⬝ᵥ threeWave s k = 1 := by
  rw [threeWave,smul_dotProduct,dotProduct_smul,wave_inner,ite_eq_left ⟨rfl,rfl⟩,
    smul_eq_mul,smul_eq_mul,← mul_assoc,← sq,inv_pow,Real.sq_sqrt massT_pos.le,
    inv_mul_cancel₀ massT_pos.ne']

theorem three_energy (s k : Bool) : threeWave s k ⬝ᵥ (lifted *ᵥ threeWave s k) ≤ 0.025662 := by
  rw [threeWave,mulVec_smul,lifted,add_mulVec,smul_mulVec,three_out (wave_count _ _ _),
    smul_zero,add_zero,smul_dotProduct,dotProduct_smul,wave_energy,smul_eq_mul,
    smul_eq_mul,← mul_assoc,← sq,inv_pow,Real.sq_sqrt massT_pos.le,
    inv_mul_le_iff₀ massT_pos]
  exact costT_bound.trans_eq (mul_comm _ _)

theorem three_in (s k : Bool) : 1.3929 ≤ threeWave s k ⬝ᵥ inputS s k := by
  rw [threeWave,inputS,smul_dotProduct,dotProduct_smul,phiS_trial,smul_eq_mul,
    smul_eq_mul,← mul_assoc (polarity _),← sq,show polarity s ^ 2 = 1 by
      cases s <;> norm_num [polarity],one_mul,le_inv_mul_iff₀ (Real.sqrt_pos.mpr massT_pos)]
  exact (mul_comm _ _).trans_le ampST

theorem three_outB (s k : Bool) : 0.9894 ≤ threeWave s k ⬝ᵥ outputB s k := by
  rw [threeWave,outputB,smul_dotProduct,dotProduct_neg,phiB_trial,neg_neg,smul_eq_mul,
    le_inv_mul_iff₀ (Real.sqrt_pos.mpr massT_pos)]
  exact (mul_comm _ _).trans_le ampBT

theorem input_norm (s k : Bool) : inputS s k ⬝ᵥ inputS s k ≤ 2 := by
  rw [inputS,smul_dotProduct,dotProduct_smul,phi_weight,ite_eq_left ⟨rfl,rfl⟩,smul_eq_mul,
    smul_eq_mul,← mul_assoc,← sq,show polarity s ^ 2 = 1 by cases s <;> norm_num [polarity],
    one_mul]
  exact phi_cap.2

theorem output_norm (s k : Bool) : outputB s k ⬝ᵥ outputB s k ≤ 1 := by
  simp [outputB,phi_weight,phiWeight]

theorem input_out (s k : Bool) : sieve *ᵥ inputS s k = 0 := by
  rw [inputS,mulVec_smul,phi,mulVec_sub]
  have hh (i : Orb) : sieve *ᵥ particle false false i = 0 :=
    three_out (by simpa [chart] using particle_number false false i)
  rw [hh,hh,sub_self,smul_zero]

theorem heat_agrees {K P : Sq (Fock Orb)} {x : Vec}
    (hk : Commute K P) (hx : P *ᵥ x = 0) (t : ℝ) :
    heat (K+P) t *ᵥ x = heat K t *ᵥ x := by
  rw [heat_shift hk,← mulVec_mulVec]
  let y : Vec := Pi.single ∅ 1
  have he : P * vecMulVec x y = 0 := by rw [mul_vecMulVec,hx]; simp
  have hh := heat_kills he t
  rw [mul_vecMulVec] at hh
  have ha := congrArg (· *ᵥ y) hh
  have hyy : y ⬝ᵥ y = 1 := by simp [y]
  rw [vecMulVec_mulVec,vecMulVec_mulVec,hyy,MulOpposite.op_one,one_smul,one_smul] at ha
  rw [ha]

theorem three_persists {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 80) (s k : Bool) :
    1.34 * Real.exp (-t*edgeGap) ≤ outputB s k ⬝ᵥ (heat exactH t *ᵥ inputS s k) := by
  have hh := lift_tangent lifted_sym edgeGap t (threeWave s k)
  rw [three_norm] at hh
  have hl : 0.99984 ≤ threeWave s k ⬝ᵥ (liftHeat lifted edgeGap t *ᵥ threeWave s k) := by
    unfold edgeGap at *
    linarith only [hh,hu,mul_le_mul_of_nonneg_left (three_energy s k) ht]
  have he := trial_mixed (lift_sym lifted_sym edgeGap t)
    (lift_short lifted_sym ht lifted_min) (lift_pos lifted_sym edgeGap t)
    _ _ _ (input_norm s k) (output_norm s k) (three_in s k) (three_outB s k) (three_norm s k) hl
  have hc : Commute exactH sieve := H_sieve.trans sieve_H.symm
  rw [liftHeat,lifted,smul_mulVec,heat_agrees (hc.smul_right _) (by
    rw [smul_mulVec,input_out,smul_zero]),dotProduct_smul,smul_eq_mul] at he
  rw [neg_mul,Real.exp_neg,mul_inv_le_iff₀ (Real.exp_pos _),mul_comm _ (Real.exp _)]
  exact he

end Time

end Lattice
end Plaquette
