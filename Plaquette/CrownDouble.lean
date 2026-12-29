module

public import Plaquette.CrownPath
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Repeated reflection of a thermal word with one small insertion. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Crown
open Filter Topology
variable {t w v u x y r q n γ : ℝ}

open Matrix NormedSpace Tensor
open scoped Matrix.Norms.L2Operator
variable {κ : Type} [Fintype κ] [DecidableEq κ]
  {A C R S Z P Q X Y : Sq κ} {f : Sq κ →ₗ[ℝ] ℝ}

variable {J : Type} [Fintype J] [DecidableEq J] {i j : J}

open Plaquette.Lattice
variable {μ : Sq κ →ₗ[ℝ] ℝ} {a b c d ε : ℝ}

variable {K U V B T : Sq κ} {s z : ℝ}

omit [DecidableEq κ] in
theorem reflect_aux (he : 0 < ε) (hx : (X*Xᵀ).trace ≤ ε^2*z)
    (hy : (Yᵀ*Y).trace ≤ z) : (X*Y).trace ≤ ε*z := by
  have hh := Board.schwarz X (ε • Y)
  rw [transpose_smul,Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_smul,trace_smul,
    trace_smul,trace_smul,smul_eq_mul,smul_eq_mul,smul_eq_mul] at hh
  apply le_of_mul_le_mul_left _ he
  linarith only [hh,hx,mul_le_mul_of_nonneg_left hy (sq_nonneg ε)]

omit [DecidableEq κ] in
theorem reflection (he : 0 < ε) (hx : (X*Xᵀ).trace ≤ ε^2*z)
    (hy : (Yᵀ*Y).trace ≤ z) : |(X*Y).trace| ≤ ε*z := by
  refine abs_le.mpr ⟨neg_le.mp ?_,reflect_aux he hx hy⟩
  rw [← trace_neg,← neg_mul]
  exact reflect_aux he (by rw [transpose_neg,neg_mul_neg];exact hx) hy

def gapTime (d : ℕ) : ℝ := (1/2:ℝ)^d

theorem gap_pos (d : ℕ) : 0 < gapTime d := by unfold gapTime; positivity

theorem gap_le (d : ℕ) : gapTime d ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

theorem gap_step (d : ℕ) : gapTime (d+1) + gapTime (d+1) = gapTime d := by
  unfold gapTime
  rw [pow_succ];ring

theorem gap_tendsto : Tendsto gapTime atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

variable [Nonempty κ]

theorem gap_trace (h : K.IsSymm) (d : ℕ) (hb : ‖B‖ ≤ 1)
    (he : 0 < ε) (hm : rms (Gibbs.avg K) Bᵀ ≤ ε^(2^d))
    (hu : Path K s U) (hs : gapTime d + s = 1) :
    |(waitFor K (gapTime d)*B*U).trace| ≤ ε * (exp K).trace := by
  induction d generalizing ε U s with
  | zero =>
    have hk := gibbs_law h
    simp only [gapTime,pow_zero] at hs
    simp only [pow_zero,pow_one] at hm
    have hh := (rms_pair hk Bᵀ U).trans (mul_le_mul hm
      ((rms_bound hk U).trans (hu.zero_size (by linarith))) (rms_nn ..) he.le)
    rw [transpose_transpose,mul_one] at hh
    change |(exp K * (B*U)).trace / (exp K).trace| ≤ ε at hh
    rw [abs_div,abs_of_pos (exp_trace_pos h)] at hh
    rw [gapTime,pow_zero,wait_one,Matrix.mul_assoc]
    exact (div_le_iff₀ (exp_trace_pos h)).mp hh
  | succ d ih =>
    have hd := gap_step d
    obtain ⟨X,Y,hx,hy,rfl⟩ := hu.cut
      (a:=1/2-gapTime (d+1)) (by linarith [gap_le d]) (b:=1/2) (by norm_num)
      (by linarith)
    rw [← Matrix.mul_assoc]
    refine reflection he ?_ ((le_abs_self _).trans (Path.bound h
      ((Path.tr h hy).cat hy) (by norm_num)))
    have hw := ((hx.cat (Path.tr h hx)).cat (.mark (show ‖Bᵀ‖ ≤ 1 by rw [norm_tr];exact hb)))
    have hf := ih (sq_pos_of_pos he)
      (by rw [← pow_mul,← Nat.pow_succ'];exact hm) hw (by linarith)
    rw [transpose_mul,transpose_mul,wait_tr h]
    simp only [← Matrix.mul_assoc]
    rw [trace_mul_comm]
    simp only [← Matrix.mul_assoc] at hf ⊢
    rw [← wait_add,hd]
    exact (le_abs_self _).trans hf


theorem gap_bound (h : K.IsSymm) (d : ℕ) (hb : ‖B‖ ≤ 1)
    (he : 0 < ε) (hm : rms (Gibbs.avg K) Bᵀ ≤ ε^(2^d))
    (hu : Path K t U) (hs : s + t = 1) (hg : gapTime d ≤ s) :
    |(waitFor K s*B*U).trace| ≤ ε * (exp K).trace := by
  have hh := gap_trace h d hb he hm (hu.cat (.free (sub_nonneg.mpr hg))) (by linarith)
  nth_rw 1 [show s = s - gapTime d + gapTime d by ring,wait_add]
  rw [Matrix.mul_assoc,Matrix.mul_assoc,trace_mul_comm,Matrix.mul_assoc,Matrix.mul_assoc]
  simpa only [Matrix.mul_assoc] using hh

end Crown
end Plaquette
