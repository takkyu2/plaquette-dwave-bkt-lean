module

public import Plaquette.Triple
public import Plaquette.Pauli
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module

/-! A pair field with a variable heat kernel between its two odd factors. -/
@[expose] public section
noncomputable section
open Matrix Finset NormedSpace
namespace Plaquette
open scoped Matrix.Norms.L2Operator
namespace Lattice
open Tensor Local


variable {κ : Type} [Fintype κ] [DecidableEq κ]

namespace Time


abbrev Channels (κ : Type) := Bool → Orb → Sq κ

def stripeOp (F : Channels κ) (q s k : Bool) :=
  F q (firstSlot s k) - F q (lastSlot s k)

def bilocal (F : Channels κ) (T : Sq κ) (q s k : Bool) :=
  stripeOp F q (!s) (!k) * T * stripeOp F q s k

def upPart (F : Channels κ) (T : Sq κ) (q : Bool) :=
  (1/16:ℝ) • ∑ s, ∑ k, (-polarity s) • bilocal F T q s k

def pulse (F : Channels κ) (T : Sq κ) :=
  (1/2:ℝ) • (upPart F T false - upPart F T true)

def form (s k : Bool) (t : ℝ) :=
  outputB s k ⬝ᵥ (heat exactH t *ᵥ inputS s k)

def amplitude (t : ℝ) := 1/16 * ∑ s, ∑ k, form s k t

theorem amplitude_low {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 80) :
    0.335 * Real.exp (-t*edgeGap) ≤ amplitude t := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_le_sum (s := univ)
    (fun s _ => sum_le_sum (s := univ) (fun k _ => three_persists ht hu s k)))
    (by norm_num : (0:ℝ) ≤ 1/16))
  simp only [Fintype.sum_bool]; exact le_of_eq (by ring)

theorem stripe_number (a q s k : Bool) :
    electrons.mat *ᵥ (stripeOp act1 q s k *ᵥ atom a) =
      (chart a q : ℝ) • (stripeOp act1 q s k *ᵥ atom a) := by
  have he : stripeOp act1 q s k *ᵥ atom a =
      particle a q (firstSlot s k) - particle a q (lastSlot s k) := sub_mulVec _ _ _
  rw [he,mulVec_sub,particle_number,particle_number,smul_sub]

theorem stripe_tr (q s k : Bool) :
    (stripeOp act1 q s k)ᵀ = stripeOp act1 (!q) s k := by
  cases q <;> simp [stripeOp,act1]

theorem heat_number {x : Vec} {n : ℝ} (hx : electrons.mat *ᵥ x = n • x) (t : ℝ) :
    electrons.mat *ᵥ (heat exactH t *ᵥ x) = n • (heat exactH t *ᵥ x) := by
  have hc : Commute electrons.mat exactH := base_comm _ _ _
  have he : Commute electrons.mat (heat exactH t) := (hc.smul_right (-t)).exp_right
  rw [mulVec_mulVec,he.eq,← mulVec_mulVec,hx,mulVec_smul]

theorem unit_corner (A : Op Orb) (a b : Bool) :
    unit a a * A * unit b b = (atom a ⬝ᵥ (A *ᵥ atom b)) • unit a b := by
  rw [unit,unit,unit,Matrix.mul_assoc,mul_vecMulVec,vecMulVec_mul_vecMulVec,vecMulVec_smul]

theorem stripe_off (a b s k : Bool) (t : ℝ) (hn : ¬(a = true ∧ b = false)) :
    unit a a * bilocal act1 (heat exactH t) false s k * unit b b = 0 := by
  rw [unit_corner,bilocal,← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec,
    ← mulVec_transpose,stripe_tr]
  rw [number_orth (stripe_number _ _ _ _) (heat_number (stripe_number _ _ _ _) _)
    (by cases a <;> cases b <;> norm_num [chart] at *),zero_smul]

theorem stripe_phi (a s k : Bool) : stripeOp act1 a s k *ᵥ atom a = phi a s k :=
  sub_mulVec _ _ _

theorem stripe_corner (s k : Bool) (t : ℝ) :
    sieve * ((-polarity s) • bilocal act1 (heat exactH t) false s k) * sieve =
      form s k t • unit true false := by
  rw [Matrix.mul_smul,Matrix.smul_mul,sieve_eq,Fintype.sum_bool,add_mul,add_mul,mul_add,mul_add,
    stripe_off true true _ _ _ (by decide),stripe_off false true _ _ _ (by decide),
    stripe_off false false _ _ _ (by decide),zero_add,zero_add,add_zero,unit_corner,bilocal,
    ← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec,← mulVec_transpose,stripe_tr,
    Bool.not_false,stripe_phi,stripe_phi,smul_smul,form,outputB,inputS,mulVec_smul,
    dotProduct_smul,neg_dotProduct,smul_eq_mul,neg_mul,mul_neg]

theorem up_corner (t : ℝ) :
    sieve * upPart act1 (heat exactH t) false * sieve =
      amplitude t • unit true false := by
  rw [upPart,Matrix.mul_smul,Matrix.smul_mul,amplitude,mul_smul]
  congr 1
  simp only [Finset.mul_sum,Finset.sum_mul,sum_smul,stripe_corner]

theorem bilocal_tr (s k : Bool) (t : ℝ) :
    (bilocal act1 (heat exactH t) false s k)ᵀ =
      bilocal act1 (heat exactH t) true (!s) (!k) := by
  rw [bilocal,bilocal,transpose_mul,transpose_mul,stripe_tr,stripe_tr,heat_tr,exactSym.eq,
    Bool.not_false,Bool.not_not,Bool.not_not,Matrix.mul_assoc]

omit [Fintype κ] [DecidableEq κ] in
theorem swap_bilocal (F : Bool → Bool → Sq κ) :
    (1/16:ℝ) • (∑ s, ∑ k, (-polarity s) • F (!s) (!k)) =
      -((1/16:ℝ) • ∑ s, ∑ k, (-polarity s) • F s k) := by
  simp only [Fintype.sum_bool,Bool.not_true,Bool.not_false,polarity,ite_true,
    Bool.false_eq_true,ite_false]
  module

omit [Fintype κ] [DecidableEq κ] in
theorem flip_up (A B : Bool → Bool → Sq κ)
    (h : ∀ s k, (A s k)ᵀ = B (!s) (!k)) :
    ((1/16:ℝ) • ∑ s, ∑ k, (-polarity s) • A s k)ᵀ =
      -((1/16:ℝ) • ∑ s, ∑ k, (-polarity s) • B s k) := by
  simp only [transpose_smul,transpose_sum,h]
  exact swap_bilocal B

theorem up_tr (t : ℝ) :
    (upPart act1 (heat exactH t) false)ᵀ = -upPart act1 (heat exactH t) true :=
  flip_up (bilocal act1 (heat exactH t) false) (bilocal act1 (heat exactH t) true)
    (fun s k => bilocal_tr s k t)

theorem pulse_corner (t : ℝ) :
    sieve * pulse act1 (heat exactH t) * sieve = amplitude t • rx := by
  have he := congrArg Matrix.transpose (up_corner t)
  rw [transpose_mul,transpose_mul,(low_proj _).symm.eq,up_tr,← Matrix.mul_assoc,
    transpose_smul,unit_tr] at he
  rw [pulse,Matrix.mul_smul,Matrix.smul_mul,sub_eq_add_neg,mul_add,add_mul,up_corner,he,rx,
    ← smul_add,smul_comm]

end Time

end Lattice
end Plaquette
