module

public import Plaquette.CrownSlide
public import Plaquette.CrownSlow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Move a contraction through a free interval in any surrounding word. -/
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

variable [Nonempty κ]

theorem slide_tiny (h : K.IsSymm) (hu : Path K t U) (hs : s+t=1)
    (hb : ‖B‖ ≤ a) (ha : 0 < a) (d : ℕ) (he : 0 < ε)
    (hm : rms (Gibbs.avg K) Bᵀ ≤ a*ε^(2^d)) (h0 : gapTime d ≤ x) (h1 : x ≤ s) :
    |slide K B U s x| ≤ a * (ε * (exp K).trace) := by
  have ht : ‖a⁻¹ • B‖ ≤ 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ha)]
    exact (inv_mul_le_iff₀ ha).mpr (by simpa)
  have hr : rms (Gibbs.avg K) (a⁻¹ • B)ᵀ ≤ ε^(2^d) := by
    rw [transpose_smul,rms_scale,abs_of_pos (inv_pos.mpr ha)]
    exact (inv_mul_le_iff₀ ha).mpr hm
  have hh := gap_bound h d ht he hr ((Path.free (sub_nonneg.mpr h1)).cat hu)
    (by linarith) h0
  rw [Matrix.mul_smul,Matrix.smul_mul,trace_smul,smul_eq_mul,abs_mul,
    abs_of_pos (inv_pos.mpr ha),inv_mul_le_iff₀ ha,← Matrix.mul_assoc] at hh
  exact hh

theorem travel (h : K.IsSymm) (hu : Path K t U) (hs : s+t=1) (hs' : 0 ≤ s)
    (hb : ‖lie K B‖ ≤ a) (ha : 0 < a) (d : ℕ) (he : 0 < ε)
    (hm : rms (Gibbs.avg K) (lie K B)ᵀ ≤ a*ε^(2^d)) :
    |(waitFor K s * B * U).trace - (B * waitFor K s * U).trace| ≤
      (gapTime d + ε)*a*(exp K).trace := by
  have hz := exp_trace_pos h
  have hh (y : ℝ) (hy : 0 ≤ y) (hys : y ≤ s) (hyg : y ≤ gapTime d) :
      |slide K B U s y - slide K B U s 0| ≤ gapTime d*a*(exp K).trace := by
    refine (slide_bound hy (fun x hx => slide_cap h hu hs hb hx.1 (hx.2.trans hys))).trans ?_
    rw [sub_zero,mul_comm _ y]
    exact (mul_le_mul_of_nonneg_right hyg (by positivity : 0 ≤ a*(exp K).trace)).trans_eq
      (mul_assoc ..).symm
  have hv : |slide K B U s s - slide K B U s 0| ≤ (gapTime d + ε)*a*(exp K).trace := by
    rw [add_mul,add_mul,add_comm]
    rcases le_total s (gapTime d) with hv|hv
    · exact (hh s hs' le_rfl hv).trans (le_add_of_nonneg_left (by positivity))
    have hf := slide_bound (B:=B) hv (fun x hx => slide_tiny h hu hs hb ha d he hm hx.1 hx.2)
    refine (abs_sub_le _ (slide K B U s (gapTime d)) _).trans
      (add_le_add (hf.trans ?_) (hh _ (gap_pos d).le hv le_rfl))
    refine (mul_le_of_le_one_right (by positivity : 0 ≤ a*(ε*(exp K).trace))
      (by linarith [hu.nn,gap_pos d] : s-gapTime d ≤ 1)).trans_eq ?_
    ring
  simpa only [slide,sub_self,sub_zero,wait_zero,mul_one,one_mul] using hv

end Crown
end Plaquette
