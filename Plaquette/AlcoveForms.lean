module

public import Plaquette.AlcoveState
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NoncommRing

/-! Quadratic-form comparison and Cauchy–Schwarz in the selected state. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

open Matrix Tensor NormedSpace
namespace Alcove
variable {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α]
    {K P Q H D W R A B : Sq ι} {r β δ t : ℝ}

variable [Nonempty ι] (h : State K P)
include h

theorem mono (e : ∀ x : ι → ℝ, x ⬝ᵥ (A *ᵥ x) ≤ x ⬝ᵥ (B *ᵥ x)) :
    mean K P A ≤ mean K P B := by
  rw [← sub_nonneg,← map_sub]
  apply positive h
  intro x
  rw [sub_mulVec,dotProduct_sub]
  exact sub_nonneg.mpr (e x)

theorem le_scalar (e : ∀ x : ι → ℝ, x ⬝ᵥ (A *ᵥ x) ≤ r * (x ⬝ᵥ x)) : mean K P A ≤ r := by
  suffices he : mean K P A ≤ mean K P (r • (1 : Sq ι)) by
    rwa [map_smul,mean_one h,smul_eq_mul,mul_one] at he
  exact mono h fun x => by simpa [smul_mulVec,dotProduct_smul] using e x

theorem upper (hb : Bound B r) (A : Sq ι) :
    mean K P (Aᵀ * B * A) ≤ r * mean K P (Aᵀ * A) := by
  rw [← smul_eq_mul r,← map_smul]
  exact mono h fun x => by simpa [smul_mulVec,dotProduct_smul] using hb.between A x

theorem schwarz_sq (A B : Sq ι) :
    (mean K P (Aᵀ * B)) ^ 2 ≤ mean K P (Aᵀ * A) * mean K P (Bᵀ * B) := by
  have hc := mean_square h B
  have hsym := mean_sym h (Aᵀ * B)
  rw [transpose_mul,transpose_transpose] at hsym
  have ht (t : ℝ) :
      0 ≤ mean K P (Aᵀ * A) - 2*t*mean K P (Aᵀ * B) + t^2*mean K P (Bᵀ * B) := by
    have hu := mean_square h (A - t • B)
    simp only [transpose_sub,transpose_smul,sub_mul,mul_sub,Matrix.smul_mul,Matrix.mul_smul,
      map_sub,map_smul,smul_eq_mul,hsym] at hu
    linarith
  rcases hc.eq_or_lt with hc|hc
  · rw [← hc,mul_zero]
    by_cases e : mean K P (Aᵀ * B) = 0
    · simp [e]
    have hu := ht ((mean K P (Aᵀ * A) + 1) / (2 * mean K P (Aᵀ * B)))
    rw [← hc,mul_zero,add_zero,mul_comm 2, mul_assoc,← mul_assoc _ 2, mul_comm _ 2] at hu
    field_simp at hu
    linarith
  · have hu := ht (mean K P (Aᵀ * B) / mean K P (Bᵀ * B))
    field_simp at hu
    linarith

theorem cross (hb : Bound B r) (hr : 0 ≤ r) (A D : Sq ι) :
    |mean K P (Aᵀ * B * D)| ≤ r * Real.sqrt (mean K P (Aᵀ * A)) * Real.sqrt (mean K P (Dᵀ * D)) := by
  have ha := mean_square h A
  have hd := mean_square h D
  rw [mul_assoc]
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,mul_pow,Real.sq_sqrt ha,Real.sq_sqrt hd]
  refine (schwarz_sq h A (B * D)).trans ?_
  rw [transpose_mul,← mul_assoc, mul_assoc Dᵀ Bᵀ]
  exact (mul_le_mul_of_nonneg_left (upper h (hb.transpose.mul hb hr hr) D) ha).trans_eq
    (by ring)


end Alcove
end Plaquette
