module

public import Plaquette.Thermo
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Quadratic form estimates for real matrices. All expectations below
are taken in the full space on which the indicated exponent acts. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
open Tensor

variable {ι : Type} [Fintype ι] {A B D : Sq ι} {r : ℝ}

theorem quad_self (x : ι → ℝ) : 0 ≤ x ⬝ᵥ x :=
  sum_nonneg fun _ _ => mul_self_nonneg _

theorem gram_quad (A : Sq ι) (x : ι → ℝ) :
    x ⬝ᵥ ((Aᵀ*A) *ᵥ x) = (A *ᵥ x) ⬝ᵥ (A *ᵥ x) := by
  rw [← mulVec_mulVec,dotProduct_mulVec,vecMul_transpose]

theorem Bound.quad (hb : Bound B r) (x : ι → ℝ) :
    x ⬝ᵥ (B *ᵥ x) ≤ r * (x ⬝ᵥ x) := by
  by_cases he : Nonempty ι
  · obtain ⟨i⟩ := he
    classical
    let M : Sq ι := Matrix.of fun p q => if p = i then x q else x p
    have hr (j : ι) : M i j = x j := by simp [M]
    have hc (j : ι) : M j i = x j := by by_cases h : j = i <;> simp [M,h]
    have h := sandwich_bound hb M i
    rw [mul_assoc] at h
    simp only [Matrix.mul_apply,transpose_apply,hr,hc] at h
    simp only [mulVec,dotProduct]
    linarith
  · have : IsEmpty ι := not_nonempty_iff.mp he
    simp [dotProduct]

theorem Bound.between (hb : Bound B r) (D : Sq ι) (x : ι → ℝ) :
    x ⬝ᵥ ((Dᵀ * B * D) *ᵥ x) ≤ r * (x ⬝ᵥ ((Dᵀ * D) *ᵥ x)) := by
  rw [gram_quad,← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec,vecMul_transpose]
  exact hb.quad _

theorem dual_contraction
    (h : ∀ x : ι → ℝ, x ⬝ᵥ ((Aᵀ*A) *ᵥ x) ≤ x ⬝ᵥ x) (x : ι → ℝ) :
    x ⬝ᵥ ((A*Aᵀ) *ᵥ x) ≤ x ⬝ᵥ x := by
  have s := quad_self (x - A *ᵥ (Aᵀ *ᵥ x))
  rw [sub_dotProduct,dotProduct_sub,dotProduct_sub,dotProduct_comm (A *ᵥ (Aᵀ *ᵥ x)) x] at s
  have ht := h (Aᵀ *ᵥ x)
  rw [gram_quad] at ht
  rw [← mulVec_mulVec]
  have he : (Aᵀ *ᵥ x) ⬝ᵥ (Aᵀ *ᵥ x) = x ⬝ᵥ (A *ᵥ (Aᵀ *ᵥ x)) := by
    rw [dotProduct_mulVec x A,← mulVec_transpose]
  rw [he] at ht
  linarith

structure Projection [DecidableEq ι] (P : Sq ι) : Prop where
  symm : P.IsSymm
  idem : P * P = P

namespace Projection
variable [DecidableEq ι] {P : Sq ι} (h : Projection P)
include h

theorem square : Pᵀ * P = P := by rw [h.symm.eq,h.idem]

theorem compl : Projection (1-P) where
  symm := by rw [IsSymm,transpose_sub,transpose_one,h.symm.eq]
  idem := by rw [sub_mul,one_mul,mul_sub,h.idem,mul_one,sub_self,sub_zero]

theorem nonneg (x : ι → ℝ) : 0 ≤ x ⬝ᵥ (P *ᵥ x) := by
  rw [← h.square,gram_quad]
  exact quad_self _

theorem le (x : ι → ℝ) : x ⬝ᵥ (P *ᵥ x) ≤ x ⬝ᵥ x := by
  simpa only [sub_mulVec,one_mulVec,dotProduct_sub,sub_nonneg] using h.compl.nonneg x

end Projection

namespace Gibbs
variable [DecidableEq ι] [Nonempty ι] {K : Sq ι} (h : K.IsSymm)
include h

theorem mono (e : ∀ x : ι → ℝ, x ⬝ᵥ (A *ᵥ x) ≤ x ⬝ᵥ (B *ᵥ x)) :
    avg K A ≤ avg K B := by
  rw [← sub_nonneg,← map_sub]
  apply positive h
  intro x
  rw [sub_mulVec,dotProduct_sub]
  exact sub_nonneg.mpr (e x)

theorem le_scalar (e : ∀ x : ι → ℝ, x ⬝ᵥ (A *ᵥ x) ≤ r * (x ⬝ᵥ x)) : avg K A ≤ r := by
  suffices he : avg K A ≤ avg K (r • (1 : Sq ι)) by
    rwa [map_smul,avg_one h,smul_eq_mul,mul_one] at he
  exact mono h fun x => by simpa [smul_mulVec,dotProduct_smul] using e x

theorem upper (hb : Bound B r) (A : Sq ι) :
    avg K (Aᵀ * B * A) ≤ r * avg K (Aᵀ * A) := by
  rw [← smul_eq_mul r,← map_smul]
  exact mono h fun x => by simpa [smul_mulVec,dotProduct_smul] using hb.between A x

theorem schwarz_sq (A B : Sq ι) :
    (avg K (Aᵀ * B)) ^ 2 ≤ avg K (Aᵀ * A) * avg K (Bᵀ * B) := by
  have hc := avg_square h B
  have hsym := avg_sym h (Aᵀ * B)
  rw [transpose_mul,transpose_transpose] at hsym
  have ht (t : ℝ) :
      0 ≤ avg K (Aᵀ * A) - 2*t*avg K (Aᵀ * B) + t^2*avg K (Bᵀ * B) := by
    have hu := avg_square h (A - t • B)
    simp only [transpose_sub,transpose_smul,sub_mul,mul_sub,Matrix.smul_mul,Matrix.mul_smul,
      map_sub,map_smul,smul_eq_mul,hsym] at hu
    linarith
  rcases hc.eq_or_lt with hc|hc
  · rw [← hc,mul_zero]
    by_cases e : avg K (Aᵀ * B) = 0
    · simp [e]
    have hu := ht ((avg K (Aᵀ * A) + 1) / (2 * avg K (Aᵀ * B)))
    rw [← hc,mul_zero,add_zero,mul_comm 2, mul_assoc,← mul_assoc _ 2, mul_comm _ 2] at hu
    field_simp at hu
    linarith
  · have hu := ht (avg K (Aᵀ * B) / avg K (Bᵀ * B))
    field_simp at hu
    linarith

theorem cross (hb : Bound B r) (hr : 0 ≤ r) (A D : Sq ι) :
    |avg K (Aᵀ * B * D)| ≤ r * Real.sqrt (avg K (Aᵀ * A)) * Real.sqrt (avg K (Dᵀ * D)) := by
  have ha := avg_square h A
  have hd := avg_square h D
  rw [mul_assoc]
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,mul_pow,Real.sq_sqrt ha,Real.sq_sqrt hd]
  refine (schwarz_sq h A (B * D)).trans ?_
  rw [transpose_mul,← mul_assoc, mul_assoc Dᵀ Bᵀ]
  exact (mul_le_mul_of_nonneg_left (upper h (hb.transpose.mul hb hr hr) D) ha).trans_eq
    (by ring)

end Gibbs
end Plaquette
