module

public import Plaquette.MirrorExp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A finite-angle loss of partition function gives a *lower* bound on
the zero-angle curvature. No differentiation of the Trotter limit. -/
@[expose] public section
noncomputable section
open Filter Topology Set
namespace Plaquette
namespace Mirror

variable {f : ℝ → ℝ} {a : ℝ}

theorem near_zero (hf : Differentiable ℝ f) (h₀ : f 0 = 0) (h₁ : deriv f 0 = 0)
    (h₂ : HasDerivAt (deriv f) a 0) {b : ℝ} (hb : a < 2*b) :
    ∃ u > 0, ∀ x ∈ Ioo 0 u, f x < b * x^2 := by
  have ht := h₂.tendsto_slope_zero_right
  simp only [h₁,sub_zero,zero_add,smul_eq_mul] at ht
  obtain ⟨u,hu,hh⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (ht.eventually (gt_mem_nhds hb))
  let g (x : ℝ) := f x - b*x^2
  have hg (t : ℝ) : HasDerivAt g (deriv f t - b*(2*t)) t := by
    simpa [g] using! (hf t).hasDerivAt.sub (((hasDerivAt_id' t).pow 2).const_mul b)
  have hd : Differentiable ℝ g := fun t => (hg t).differentiableAt
  refine ⟨u,hu,?_⟩
  intro x hx
  obtain ⟨t,ht',h⟩ := exists_deriv_eq_slope g hx.1 hd.continuous.continuousOn hd.differentiableOn
  have he : t⁻¹ * deriv f t < 2*b := hh ⟨ht'.1,ht'.2.trans hx.2⟩
  rw [inv_mul_lt_iff₀ ht'.1] at he
  have hn : deriv g t < 0 := by rw [(hg t).deriv]; linarith
  rw [h,sub_zero,div_lt_iff₀ hx.1,zero_mul] at hn
  simpa [g,h₀,sub_neg] using hn

theorem dyadic (hf : Differentiable ℝ f) (h₀ : f 0 = 0) (h₁ : deriv f 0 = 0)
    (h₂ : HasDerivAt (deriv f) a 0) (hd : ∀ x, f (2*x) ≤ 4*f x)
    {x : ℝ} (hx : 0 < x) :
    2 * f x ≤ a * x^2 := by
  by_contra! h
  let b := f x / x^2
  have hb : a < 2*b := by
    unfold b
    rw [← mul_div_assoc,lt_div_iff₀ (by positivity)]
    exact h
  obtain ⟨u,hu,hh⟩ := near_zero hf h₀ h₁ h₂ hb
  obtain ⟨m,hm⟩ := exists_pow_lt_of_lt_one (div_pos hu hx) (by norm_num : (1/2:ℝ) < 1)
  have hl (n : ℕ) : b*( (1/2:ℝ)^n*x)^2 ≤ f ((1/2:ℝ)^n*x) := by
    induction n with
    | zero =>
      rw [pow_zero,one_mul]
      exact le_of_eq (div_mul_cancel₀ _ (by positivity : x^2 ≠ 0))
    | succ n ih =>
      set t := (1/2:ℝ)^(n+1)*x
      have he : 2*t = (1/2:ℝ)^n*x := by unfold t; rw [pow_succ]; ring
      have hp := hd t
      rw [← he] at ih
      linarith
  exact (hh _ ⟨by positivity,(lt_div_iff₀ hx).mp hm⟩).not_ge (hl m)

end Mirror
end Plaquette
