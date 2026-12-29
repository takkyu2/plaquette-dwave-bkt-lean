module

public import Plaquette.MarkSeparation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Two independent scales for suppression of the signed coefficients (E1). -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Beads

variable {E V : Type} [DecidableEq E] [DecidableEq V] [Fintype V]
    {A : Finset E} {ends : E → Finset V} {F : Finset E → (V → ℂ) → ℂ}

theorem large_decay {δ C R : ℝ} {m n : ℕ} (hn : m ≤ 64*n) (h : 0 < δ)
    (hc : δ ≤ C) (hr : 1 < R) (hd : 2 / R ≤ (δ/C)^64) :
    2^m * ((2/R)^n * C^m) ≤ 2^m * (2^m * δ^m) := by
  have hC : 0 < C := h.trans_le hc
  have hp : (2/R)^n ≤ (δ/C)^m := by
    apply (pow_le_pow_left₀ (by positivity) hd n).trans
    rw [← pow_mul]
    exact pow_le_pow_of_le_one (by positivity) ((div_le_one hC).mpr hc) hn
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (mul_le_mul_of_nonneg_right hp (pow_nonneg hC.le m)).trans
  rw [← mul_pow,div_mul_cancel₀ _ hC.ne']
  exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))

theorem separation (hs : Sparse A ends) (hn : Fintype.card V ≤ 2*A.card)
    {δ C R : ℝ} (h : 0 < δ) (hc : δ ≤ C) (hr : 1 < R) (hd : 2 / R ≤ (δ/C)^64)
    (hf : ∀ D ⊆ A, Differentiable ℂ (F D))
    (hb : ∀ D ⊆ A, ∀ w, (∀ v, ‖w v‖ ≤ R) → ‖F D w‖ ≤ C^A.card)
    (hu : Few A ends F δ) :
    ‖mob (fun D => F D 1) A‖ ≤ (16*δ)^A.card := by
  rw [decompose F A]
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ _ ∈ (univ : Finset V).powerset, 2^A.card * (2^A.card * δ^A.card) := by
      refine sum_le_sum fun U _ => ?_
      rcases le_total (64*U.card) A.card with hi | hi
      · exact small hs hu hi h.le
      exact (large hr hf hb).trans (large_decay hi h hc hr hd)
    _ ≤ _ := by
      rw [sum_const,card_powerset,card_univ,nsmul_eq_mul]
      push_cast
      apply (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hn) (by positivity)).trans
      rw [pow_mul,← mul_pow,← mul_pow,← mul_pow]
      exact le_of_eq (by ring)

theorem uniform_radius {δ C : ℝ} (h : 0 < δ) (hc : δ ≤ C) :
    ∃ R > (1 : ℝ), 2 / R ≤ (δ/C)^64 := by
  have : 0 < C := h.trans_le hc
  have hu : 0 < (δ/C)^64 := by positivity
  refine ⟨2/(δ/C)^64+2,by linarith [show 0 < 2/(δ/C)^64 by positivity],?_⟩
  rw [div_le_iff₀ (by positivity),mul_add,mul_div_cancel₀ _ hu.ne']
  linarith

/-- The inactive-edge normalization is inside the finite difference, even for vanishing weights. -/
def residual (G : E → ℂ) (F : Finset E → (V → ℂ) → ℂ) (A D : Finset E) (w : V → ℂ) :=
  pad G (fun U => F U w) A D

theorem signed_bound (G : E → ℂ) (hs : Sparse A ends) (hn : Fintype.card V ≤ 2*A.card)
    {δ C R : ℝ} (h : 0 < δ) (hc : δ ≤ C) (hr : 1 < R) (hd : 2 / R ≤ (δ/C)^64)
    (hf : ∀ D ⊆ A, Differentiable ℂ (F D))
    (hb : ∀ D ⊆ A, ∀ w, (∀ v, ‖w v‖ ≤ R) → ‖residual G F A D w‖ ≤ C^A.card)
    (hu : Few A ends (residual G F A) δ) :
    ‖correction G (fun D => F D 1) A‖ ≤ (16*δ)^A.card :=
  separation hs hn h hc hr hd (fun _ hD => (hf _ hD).mul_const _) hb hu

end Beads
end Plaquette
