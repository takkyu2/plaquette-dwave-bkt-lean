module

public import Plaquette.ProbeFlow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A triangle bound on the energy of a sum of local probes. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Height
open Tensor

variable {n : ℕ}


variable {I J : Flow n} {C : Op n} {a b : ℝ} {j : ℕ}

theorem balance_scale (C : Op n) (I J : Flow n) (r : ℝ) :
    balance C I (r • J) = r * balance C I J := by
  rw [balance,unspent,curl_smul,mulVec_smul,rot_smul,← smul_sub,edge_smul]
  rfl

theorem scale_balance (C : Op n) (I J : Flow n) (r : ℝ) :
    balance C (r • I) J = r * balance C I J := smul_edge ..

theorem balance_det (C : Op n) (h : C.IsSymm) (I J : Flow n) :
    balance C (I+J) (I+J) =
      balance C I I + 2*balance C I J + balance C J J := by
  have he := balance_symm h J I
  unfold balance at *
  rw [unspent_add,edge_add,add_edge,add_edge,he]
  ring

theorem balance_square (j : ℕ) (I J : Flow n) :
    balance (reg n j) I J ^2 ≤ balance (reg n j) I I * balance (reg n j) J J := by
  let B := balance (reg n j)
  change B I J ^ 2 ≤ B I I * B J J
  have ht (t : ℝ) : 0 ≤ B I I - 2*t*B I J + t^2*B J J := by
    have hu := balance_nonneg j (I+(-t) • J)
    rw [balance_det _ (reg_symm ..),balance_scale,scale_balance,balance_scale] at hu
    unfold B; linarith
  rcases (show 0 ≤ B J J from balance_nonneg ..).eq_or_lt with hc|hc
  · rw [← hc,mul_zero]
    by_cases he : B I J = 0
    · simp [he]
    have hv := ht ((B I I+1)/(2*B I J))
    rw [← hc,mul_zero,add_zero] at hv
    field_simp at hv
    linarith
  · have hv := ht (B I J / B J J)
    field_simp at hv
    linarith

def Measured (j : ℕ) (I : Flow n) (a : ℝ) :=
  0 ≤ a ∧ balance (reg n j) I I ≤ 4096*a^2

theorem Measured.add (h : Measured j I a) (k : Measured j J b) :
    Measured j (I+J) (a+b) := by
  obtain ⟨ha,hi⟩ := h
  obtain ⟨hb,hj⟩ := k
  have hh : balance (reg n j) I J ≤ 4096*a*b := by
    refine le_of_sq_le_sq ?_ (by positivity)
    exact (balance_square j I J).trans ((mul_le_mul hi hj (balance_nonneg ..)
      (by positivity)).trans_eq (by ring))
  refine ⟨by positivity,?_⟩
  rw [balance_det _ (reg_symm ..)]
  linarith

theorem Measured.smul (h : Measured j I a) (r : ℝ) : Measured j (r • I) (|r| *a) := by
  refine ⟨mul_nonneg (abs_nonneg _) h.1,?_⟩
  rw [scale_balance,balance_scale,mul_pow,sq_abs,← mul_assoc,← sq]
  exact (mul_le_mul_of_nonneg_left h.2 (sq_nonneg r)).trans_eq (by ring)

theorem Measured.mono (h : Measured j I a) (hab : a ≤ b) : Measured j I b :=
  ⟨h.1.trans hab,h.2.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ h.1 hab _) (by norm_num))⟩

theorem Measured.empty (n j : ℕ) : Measured j (0:Flow n) 0 := by
  unfold Measured
  simp [balance,zero_edge]

theorem Measured.pay (h : Measured j I a) :
    credit (reg n j) I ≤ Real.exp (2048*a^2) :=
  Real.exp_le_exp.mpr (by linarith only [h.2])

end Height
end Plaquette
