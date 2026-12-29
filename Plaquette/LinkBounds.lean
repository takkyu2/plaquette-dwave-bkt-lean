module

public import Plaquette.CounterTrial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A four-dimensional uniform bound and aligned trial energies
with no assumptions on the Gibbs state. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Local
open Tensor


theorem gain_form_sym (B : Labels → Labels → ℝ) (h : ∀ i j, B i j = B j i) :
    (Matrix.of B).IsSymm := by
  ext i j
  exact h j i

def bondGain (p q : Bool) : Sq Labels := Matrix.of fun i j =>
  resol exactSym (sent p q i) (sent p q j)

theorem gain_sym (p q : Bool) : (bondGain p q).IsSymm :=
  gain_form_sym _ fun i j => resol_swap exactSym (sent p q i) (sent p q j)

theorem gain_same (p : Bool) : bondGain p p = -Kmat center 2 tuned := by
  ext i j
  rw [bondGain,of_apply,Matrix.neg_apply,Kmat_eq,neg_neg,across_sign,across_sign,resol_smul,
    smul_resol,ite_eq_left rfl,ite_eq_left rfl,parallel_eq,parallel_eq]
  cases p <;> simp [polarity]

theorem gain_across {p q : Bool} (h : p ≠ q) (i j : Labels) :
    bondGain p q i j = via i j := by
  rw [bondGain,of_apply,across_sign,across_sign,resol_smul,smul_resol,ite_eq_right h,ite_eq_right h]
  cases p <;> simp [polarity,via]

theorem cap_slab (s b : ℝ) :
    s^2 * via (false,false) (false,false) + b^2 * via (true,true) (true,true) +
      2*s*b * via (false,false) (true,true) ≤ 114*(s^2 + b^2) := by
  have ht := resol_nonneg (h := exactSym) center_matches.nonneg
    (b • opposite (false,false) - s • opposite (true,true))
  have he (i j : Labels) : resol exactSym (opposite i) (opposite j) = via i j := rfl
  simp only [resol_sub,sub_resol,resol_smul,smul_resol,he] at ht
  rw [via_sym (true,true) (false,false)] at ht
  linarith only [ht,mul_le_mul_of_nonneg_left (add_le_add via_ss via_bb)
    (add_nonneg (sq_nonneg s) (sq_nonneg b))]

def gainPoly (A : Sq Labels) (f : Labels → ℝ) :=
  ∑ i, ∑ j, A i j * f i * f j

theorem gain_cross_formula {p q : Bool} (h : p ≠ q) (f : Labels → ℝ) :
    gainPoly (bondGain p q) f =
      f (false,false)^2 * via (false,false) (false,false) +
      f (true,true)^2 * via (true,true) (true,true) +
      2*f (false,false)*f (true,true) * via (false,false) (true,true) +
      f (false,true)^2 * via (false,true) (false,true) +
      f (true,false)^2 * via (true,false) (true,false) := by
  simp only [gainPoly,Fintype.sum_prod_type,Fintype.sum_bool,gain_across h]
  repeat rw [via_off (by norm_num [excess,count] : excess (true,true) ≠ excess (true,false))]
  have hz (i j : Labels) (hne : excess i ≠ excess j) : via i j = 0 := via_off hne
  simp only [hz (false,false) (false,true) (by norm_num [excess,count]),
    hz (false,false) (true,false) (by norm_num [excess,count]),
    hz (false,true) (false,false) (by norm_num [excess,count]),
    hz (false,true) (true,false) (by norm_num [excess,count]),
    hz (false,true) (true,true) (by norm_num [excess,count]),
    hz (true,false) (false,false) (by norm_num [excess,count]),
    hz (true,false) (false,true) (by norm_num [excess,count]),
    hz (true,false) (true,true) (by norm_num [excess,count]),
    hz (true,true) (false,true) (by norm_num [excess,count]),
    via_sym (true,true) (false,false),zero_mul,zero_add,add_zero]
  ring

theorem gain_cross_cap {p q : Bool} (h : p ≠ q) (f : Labels → ℝ) :
    gainPoly (bondGain p q) f ≤ 114 * (f ⬝ᵥ f) := by
  rw [gain_cross_formula h]
  simp only [dotProduct,Fintype.sum_prod_type,Fintype.sum_bool]
  linarith only [cap_slab (f (false,false)) (f (true,true)),
    mul_le_mul_of_nonneg_left (via_sb (by decide : false ≠ true)) (sq_nonneg (f (false,true))),
    mul_le_mul_of_nonneg_left (via_sb (by decide : true ≠ false)) (sq_nonneg (f (true,false))),
    sq_nonneg (f (false,true)),sq_nonneg (f (true,false))]

def aligned (p : Bool) (i : Bool) : ℝ := if i then polarity p else 1
def alignedPair (p q : Bool) (i : Labels) : ℝ := aligned p i.1 * aligned q i.2

theorem align_cross {p q : Bool} (h : p ≠ q) :
    165/4 ≤ gainPoly (bondGain p q) (alignedPair p q) / 4 := by
  rw [gain_cross_formula h]
  have hp : polarity p * polarity q = -1 := by
    cases p <;> cases q <;> first | contradiction | norm_num [polarity]
  simp only [alignedPair,aligned,ite_true,Bool.false_eq_true,ite_false,hp,one_mul,mul_one]
  have hu (s : Bool) : polarity s ^ 2 = 1 := by cases s <;> norm_num [polarity]
  rw [hu,hu]
  linarith only [via_oriented,via_nonneg (false,true),via_nonneg (true,false)]

theorem align_spin (p : Bool) (c j z b : ℝ) :
    gainPoly (-spinLink c j z b) (alignedPair p p) / 4 = -c + j/4 := by
  have hp : polarity p * polarity p = 1 := by cases p <;> norm_num [polarity]
  simp only [gainPoly,Fintype.sum_prod_type,Fintype.sum_bool,Matrix.neg_apply,spinLink,of_apply,
    alignedPair,aligned,ite_true,Bool.false_eq_true,ite_false,hp,one_mul,mul_one]
  have ht : polarity p ^ 2 = 1 := by rw [sq,hp]
  generalize polarity p = t at ht ⊢
  norm_num [transverse,sp,sz,count]
  linear_combination (j/4-c/2+z/8)*ht

theorem align_same (p : Bool) :
    gainPoly (bondGain p p) (alignedPair p p) / 4 =
      -constant center 2 tuned + J center 2 tuned/4 := by
  rw [gain_same,center_matches.K_spin,align_spin]

end Local
end Plaquette
