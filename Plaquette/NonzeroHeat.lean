module

public import Plaquette.GasHeat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Strict suppression of an isolated charged letter. The zero mode is imposed only in the last evaluation. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Height
open Tensor

variable {n : ℕ}


def Quantized (s : ℝ) (η : Face n) :=
  ∃ t : ℤ, ∑ x, η x = 2*Real.pi*s*(t:ℝ)

theorem imag_mass (s : ℝ) (m : Site n → ℤ) :
    ∑ x, imagLetter s m x = 2*Real.pi*s*(↑(∑ x, m x):ℝ) := by
  simp only [imagLetter,Pi.smul_apply,smul_eq_mul,Jacobi.z,← Finset.mul_sum,Int.cast_sum]

theorem imag_legal (s : ℝ) (m : Site n → ℤ) : Quantized s (imagLetter s m) :=
  ⟨_,imag_mass s m⟩

theorem imag_empty {s : ℝ} (hs : 0 < s) (m : Site n → ℤ) :
    (∑ x, imagLetter s m x = 0) ↔ ∑ x, m x = 0 := by
  rw [imag_mass,mul_eq_zero]
  rw [or_iff_right (by positivity),Int.cast_eq_zero]

theorem Quantized.add {s : ℝ} {η ξ : Face n} (h : Quantized s η) (k : Quantized s ξ) :
    Quantized s (η+ξ) := by
  obtain ⟨t,ht⟩ := h
  obtain ⟨u,hu⟩ := k
  refine ⟨t+u,?_⟩
  simp only [Pi.add_apply,sum_add_distrib,ht,hu,Int.cast_add,mul_add]

theorem Quantized.gap {s : ℝ} {η : Face n} (h : Quantized s η)
    (h₀ : ∑ x, η x ≠ 0) : (2*Real.pi*s)^2 ≤ (∑ x, η x)^2 := by
  obtain ⟨t,ht⟩ := h
  have hn : t ≠ 0 := fun he => h₀ (by rw [ht,he,Int.cast_zero,mul_zero])
  have hd : (1:ℤ) ≤ t^2 := (Int.add_one_le_iff.mpr (sq_pos_of_ne_zero hn))
  rw [ht,mul_pow (2*Real.pi*s)]
  exact le_mul_of_one_le_right (sq_nonneg _) (by exact_mod_cast hd)

theorem nonzero_heat {s : ℝ} {j k a : ℕ} (h : j < k) (I : Flow n) {η : Face n}
    {o : Site n} (hη : Quantized s η) (h₀ : ∑ x, η x ≠ 0)
    (hw : Within o (a*spanR j) η) :
    ‖heat (part n j k) (curl I) η‖ * credit (reg n k) I ≤
      credit (reg n j) I * Real.exp (-Real.pi^2*s^2/(16*(2*(a:ℝ)+25)^2)) := by
  rw [advance]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (credit_pos ..).le
  have hm := (hη.gap h₀).trans (part_charge h a hw)
  rw [le_div_iff₀ (by positivity)]
  linarith only [hm]

def closeHeat (j : ℕ) (x y : Face n) :=
  if ∑ i, y i = 0 then heat (stock n j) x y else 0

theorem close_le (j : ℕ) (I : Flow n) (η : Face n) :
    ‖closeHeat j (curl I) η‖ ≤ credit (reg n j) I := by
  unfold closeHeat; split
  · exact heat_end _ _ ‹_›
  rw [norm_zero]
  exact (credit_pos ..).le

theorem close_step (j k : ℕ) (x y : Face n) :
    closeHeat j x y = heat (part n j k) x y * closeHeat k x y := by
  unfold closeHeat; split
  · exact step_heat ..
  rw [mul_zero]

theorem initial_decay (s : ℝ) (f : Flow n) (u : Face n) (A : Flow n) (m : Site n → ℤ) :
    ‖gasTerm s f u A m (reg n 0)‖ * credit (reg n 0) (realLetter s A) =
      Real.exp (edge A f/s^2) * Real.exp (-(2*Real.pi*s)^2/32 * (∑ x, (m x:ℝ)^2)) := by
  rw [initial_credit,start_reg,imagLetter,bil_smul,bil,smul_mulVec,one_mulVec,dotProduct_smul,
    smul_eq_mul]
  congr 2
  simp only [dotProduct,Jacobi.z,← sq]
  ring

end Height
end Plaquette
