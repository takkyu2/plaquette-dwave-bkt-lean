module

public import Plaquette.Forms
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Bounds from local lowering operators. The rest of the system is arbitrary.
Only the terms meeting the chosen plaquette have to be estimated. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
open Tensor
namespace Gibbs

variable {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α]
    {K H D W R : Sq ι} {A : α → Sq ι} {r β δ : ℝ}

theorem dual_le_one (hR : Projection R) (hA : ∑ i, (A i)ᵀ * A i = R)
    (i : α) (x : ι → ℝ) :
    x ⬝ᵥ ((A i * (A i)ᵀ) *ᵥ x) ≤ x ⬝ᵥ x := by
  refine dual_contraction (fun y => ?_) x
  refine le_trans ?_ (hR.le y)
  rw [← hA,sum_mulVec,dotProduct_sum]
  exact single_le_sum (s := univ) (f := fun j => y ⬝ᵥ (((A j)ᵀ * A j) *ᵥ y))
    (fun j _ => by rw [gram_quad]; exact quad_self _) (mem_univ i)

theorem drop_identity (H D W A : Sq ι) (β t : ℝ) (ha : D * A = 0)
    (hc : Commute (H - D - W) A) :
    Aᵀ * ((-β) • H * A - A * ((-β) • H) - t • A) =
      β • (Aᵀ * A * D + Aᵀ * A * W - Aᵀ * W * A) - t • (Aᵀ * A) := by
  have he : H * A - A * H = W * A - (A * D + A * W) := by
    have hu := hc.eq
    rw [sub_mul,sub_mul,ha,sub_zero,mul_sub,mul_sub] at hu
    rw [show H * A = A * H - A * D - A * W + W * A from sub_eq_iff_eq_add.mp hu]
    abel
  rw [Matrix.smul_mul,Matrix.mul_smul,← smul_sub,he,neg_smul,← smul_neg,neg_sub,
    mul_sub,Matrix.mul_smul,Matrix.mul_smul,mul_sub,mul_add,← mul_assoc,← mul_assoc,← mul_assoc]

variable [Nonempty ι]

theorem drop_sum (hh : H.IsSymm) (hβ : 0 ≤ β)
    (hR : Projection R) (hA : ∑ i, (A i)ᵀ * A i = R)
    (ha : ∀ i, D * A i = 0) (hc : ∀ i, Commute (H - D - W) (A i))
    (hd : R * D = D) (hw : Bound W r) (t : ℝ) :
    let ω := avg ((-β) • H)
    β * (ω D + ω (R * W) - r * ω R) - t * ω R ≤
      Fintype.card α * Real.exp (-t) := by
  let ω := avg ((-β) • H)
  have hs := hh.smul (-β)
  have hl (i : α) :
      β * (ω ((A i)ᵀ * A i * D) + ω ((A i)ᵀ * A i * W) -
        r * ω ((A i)ᵀ * A i)) - t * ω ((A i)ᵀ * A i) ≤ Real.exp (-t) := by
    have he := passive hs (A i) t
    rw [drop_identity H D W _ β t (ha i) (hc i),map_sub,map_smul,map_smul,map_sub,map_add,
      smul_eq_mul,smul_eq_mul] at he
    have hb : ω (A i * (A i)ᵀ) ≤ 1 :=
      le_scalar hs fun x => by rw [one_mul]; exact dual_le_one hR hA i x
    have hu := upper hs hw (A i)
    refine le_trans ?_ (he.trans (mul_le_of_le_one_right (Real.exp_pos _).le hb))
    exact sub_le_sub (mul_le_mul_of_nonneg_left (sub_le_sub le_rfl hu) hβ) le_rfl
  have ht := sum_le_sum (s := univ) fun i _ => hl i
  simp only [sum_sub_distrib,← Finset.mul_sum,sum_add_distrib,← map_sum,
    ← Finset.sum_mul,hA,hd,sum_const,card_univ,nsmul_eq_mul] at ht
  exact ht

theorem root_bound (hK : K.IsSymm) (hR : Projection R) :
    0 ≤ avg K R ∧ avg K R ≤ Real.sqrt (avg K R) ∧ Real.sqrt (avg K R) ≤ 1 := by
  have hp := positive hK hR.nonneg
  have hm : avg K R ≤ 1 := le_scalar hK fun x => by rw [one_mul]; exact hR.le x
  have hr := Real.sqrt_le_sqrt hm
  rw [Real.sqrt_one] at hr
  exact ⟨hp,by nlinarith [Real.sq_sqrt hp,Real.sqrt_nonneg (avg K R)],hr⟩

theorem proj_cross (hK : K.IsSymm) (hR : Projection R) (hw : Bound W r) (hr : 0 ≤ r) :
    |avg K (R * W)| ≤ r * Real.sqrt (avg K R) := by
  have hc := cross hK hw hr R 1
  rw [hR.square,transpose_one,one_mul,avg_one hK,Real.sqrt_one,
    mul_one,mul_one,hR.symm.eq] at hc
  exact hc

end Gibbs
end Plaquette
