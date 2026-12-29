module

public import Plaquette.WakeGrad
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Exponential flatness in both real angles from first derivatives around the entire period. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

open Matrix Tensor NormedSpace Net Filter Topology
open scoped Matrix.Norms.Operator ComplexConjugate
namespace Wake
variable {J : Type} [Fintype J] [DecidableEq J] {n : ℕ}
    {A : Sq J} {T : Bond n → Sq J} {θ w a : LinkField n}
    {x : Site n} {s : Finset (Bond n)}

open Metric
variable {P I E : Type} [Fintype P] [DecidableEq P] [Fintype I] [Fintype E]
    (c : Cell P I E) {k : Option ℕ} {β : ℝ}

theorem oscillation (f : ℝ → ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hp : Function.Periodic f a) (hd : ∀ t, DifferentiableAt ℝ f t ∧ |deriv f t| ≤ b) (t : ℝ) :
    |f t - f 0| ≤ a*b := by
  obtain ⟨m,hm,_⟩ := existsUnique_sub_zsmul_mem_Ico ha t 0
  rw [← hp.sub_zsmul_eq m]
  have ht : t - m • a < a := by simpa using hm.2
  rcases hm.1.eq_or_lt with he|he
  · rw [← he,sub_self,abs_zero];exact mul_nonneg ha.le hb
  have h : Differentiable ℝ f := fun x => (hd x).1
  obtain ⟨x,_,hx⟩ := exists_deriv_eq_slope f he h.continuous.continuousOn h.differentiableOn
  have hi := (hd x).2
  rw [hx,sub_zero,abs_div,abs_of_pos he,div_le_iff₀ he] at hi
  exact hi.trans ((mul_le_mul_of_nonneg_left ht.le hb).trans_eq (mul_comm ..))

def price (c : Cell P I E) (n : ℕ) (k : Option ℕ) (β : ℝ) (t u : ℝ) :=
  -β⁻¹ * Real.log (zRatio c k β (ray (ray (0:LinkField n) false t) true u))

theorem quiet (hk : valid (Mode n P) k) (hr : Quiet c n k β) (hβ : 0 < β) (t u : ℝ) :
    |price c n k β t u - price c n k β 0 0| ≤ β⁻¹ * (8*Real.pi*slope n) := by
  have hz : Pure (0:LinkField n) := by intro i;simp
  have h₁ := oscillation _ (by positivity) (slope_nn n) (repeated c 0 false k β)
    (gradient c hk hr hz false) t
  have h₂ := oscillation _ (by positivity) (slope_nn n) (repeated c _ true k β)
    (gradient c hk hr (hz.ray false t) true) u
  rw [price,price,← mul_sub,abs_mul,abs_neg,abs_inv,abs_of_pos hβ]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hβ.le)
  simp only [line,ray,Complex.ofReal_zero,zero_smul,add_zero] at h₁ h₂ ⊢
  rw [abs_le] at h₁ h₂ ⊢
  constructor <;> linarith

end Wake
end Plaquette
