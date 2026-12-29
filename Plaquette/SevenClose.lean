module

public import Plaquette.SevenExclude
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! Resolving the two eigenvectors separately by charge.
This controls the bases themselves, including the phase of the transition. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Seven
open Tensor Matrix

variable {A : Op Orb} {x y z v : Vec} {E r s : ℝ}

theorem Ground.orient (u : Ground A x r E) (v : Vec) :
    ∃ w : Vec, Ground A w r E ∧ 0 ≤ w ⬝ᵥ v := by
  rcases le_total 0 (x ⬝ᵥ v) with h|h
  · exact ⟨x,u,h⟩
  · refine ⟨-x,⟨?_,?_,?_,u.upper⟩,?_⟩
    · rw [neg_dotProduct,dotProduct_neg,neg_neg,u.unit]
    · rw [mulVec_neg,u.eigen,smul_neg]
    · rw [mulVec_neg,u.charge,smul_neg]
    · rw [neg_dotProduct]; exact neg_nonneg.mpr h

theorem force (o : x ⬝ᵥ z = 0) (u : Ground A x r E)
    (t : ℝ) (e : v = z + t • x) (f : Fit A v r) (q : Clear A z) :
    z ⬝ᵥ z ≤ (1/10^8)^2 := by
  have p : 0.01 * (z ⬝ᵥ z) ≤ z ⬝ᵥ defect A v := by
    have g : z ⬝ᵥ x = 0 := (dotProduct_comm _ _).trans o
    have h : z ⬝ᵥ defect A v = z ⬝ᵥ (A *ᵥ z) - star * (z ⬝ᵥ z) := by
      simp only [defect,e,mulVec_add,mulVec_smul,u.eigen,dotProduct_sub,
        dotProduct_add,dotProduct_smul,smul_eq_mul,g,mul_zero,add_zero]
    rw [h,star]
    unfold Clear bottom at q
    linarith only [q,quad_self z]
  have b := (pow_le_pow_left₀ (mul_nonneg (by norm_num : (0:ℝ) ≤ 0.01)
    (quad_self _)) p 2).trans ((cs _ _).trans (mul_le_mul_of_nonneg_left f.resid (quad_self _)))
  have c : 0.01^2 * (z ⬝ᵥ z)^2 ≤ (z ⬝ᵥ z) * (1/10^10)^2 := by rwa [mul_pow] at b
  by_contra! h
  nlinarith only [c,mul_pos (lt_trans (by norm_num : (0:ℝ) < (1/10^8)^2) h)
    (sub_pos.mpr h)]

structure Near (v x : Vec) (E : ℝ) : Prop where
  close : (v - x) ⬝ᵥ (v - x) ≤ (5/10^7)^2
  energy : |E-star| ≤ 2/10^10

theorem align (a : A.IsSymm) (u : Ground A x r E) (w : Ground A y s E)
    (ne : r ≠ s) (o : 0 ≤ x ⬝ᵥ v) (f : Fit A v r)
    (l : ∀ z, x ⬝ᵥ z = 0 → y ⬝ᵥ z = 0 → Clear A z) : Near v x E := by
  let t := x ⬝ᵥ v
  let z := v - t • x
  have k := charge_orth w.charge f.charge ne.symm
  have j := charge_orth w.charge u.charge ne.symm
  have b : x ⬝ᵥ z = 0 := by
    simp [z,t,dotProduct_sub,dotProduct_smul,u.unit]
  have d : y ⬝ᵥ z = 0 := by
    simp [z,t,dotProduct_sub,dotProduct_smul,j,k]
  have p := force b u t (sub_add_cancel v (t • x)).symm f (l z b d)
  have eq : v ⬝ᵥ x = t := dotProduct_comm _ _
  have len : z ⬝ᵥ z = v ⬝ᵥ v - t^2 := by
    rw [show z = v - t • x from rfl,sub_dotProduct,dotProduct_sub,dotProduct_sub,
      smul_dotProduct,smul_dotProduct,dotProduct_smul,dotProduct_smul,u.unit,eq]
    simp only [smul_eq_mul,t]
    ring
  have low : 1 - 1/10^14 ≤ t := by
    change 0 ≤ t at o
    by_contra! g
    nlinarith only [len,p,f.low,mul_pos (sub_pos.mpr g)
      (show 0 < 1 - 1/10^14 + t by linarith only [o])]
  constructor
  · rw [sub_dotProduct,dotProduct_sub,dotProduct_sub,eq,u.unit]
    change v ⬝ᵥ v - t - (t-1) ≤ _
    linarith only [low,f.high]
  · have h : x ⬝ᵥ defect A v = (E-star) * t := by
      rw [defect,dotProduct_sub,symm_dot a x,u.eigen,smul_dotProduct,dotProduct_smul,
        smul_eq_mul,smul_eq_mul,sub_mul]
    have r := cs x (defect A v)
    rw [h,u.unit,one_mul] at r
    have q : |(E-star) * t| ≤ 1/10^10 := by
      apply le_of_sq_le_sq _ (by norm_num)
      rw [sq_abs]
      exact r.trans f.resid
    rw [abs_mul,abs_of_nonneg (show 0 ≤ t from o)] at q
    nlinarith only [q,mul_le_mul_of_nonneg_left low (abs_nonneg (E-star))]

end Seven
end Plaquette
