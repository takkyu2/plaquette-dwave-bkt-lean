module

public import Plaquette.WakePrice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Absorb the polynomial volume factor into an explicit exponential finite-size bound. -/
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

theorem slope_residual (n : ℕ) (hβ : 0 < β) :
    β⁻¹ * (8*Real.pi*slope n) ≤ (8*Real.pi) * residual β n := by
  have he : β⁻¹ * slope n ≤ residual β n := by
    have hp : 0 ≤ (side n:ℝ)^2 * (2*(side n:ℝ)^2+1) * (1/2:ℝ)^side n := by positivity
    rw [slope,eps,card_bond,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,residual,div_div_eq_mul_div,div_one]
    field_simp
    nlinarith only [mul_nonneg hp (sq_nonneg (side n:ℝ))]
  calc
    _ = (8*Real.pi)*(β⁻¹*slope n) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left he (by positivity)

theorem late (β : ℝ) : ∀ᶠ n in atTop, (8*Real.pi+1)*residual β n ≤ (3/4:ℝ)^side n := by
  have h (j : ℕ) : Tendsto (fun n => (side n : ℝ)^j * (2/3 : ℝ)^side n) atTop (𝓝 0) :=
    (tendsto_pow_const_mul_const_pow_of_lt_one j (by norm_num : (0:ℝ) ≤ 2/3)
      (by norm_num)).comp (tendsto_add_atTop_nat 4)
  have ht := (((((h 6).const_mul 4).add ((h 4).const_mul 4)).add (h 2)).const_mul
    (96/β)).const_mul (8*Real.pi+1)
  simp only [mul_zero,add_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with n hn
  rw [← div_le_one (by positivity : (0:ℝ) < (3/4:ℝ)^side n)]
  simp only [residual,show (1/2:ℝ)=(2/3)*(3/4) by norm_num,mul_pow]
  simp only [mul_div_assoc,mul_div_cancel_right₀ _ (by positivity : (3/4:ℝ)^side n ≠ 0)]
  linarith only [hn]

def Flat (c : Cell P I E) (n : ℕ) (k : Option ℕ) (β : ℝ) :=
  ∀ (t u : ℝ) (i : Bool),
    |price c n k β t u - price c n k β 0 0| + |stiffness c n k β i| ≤ (3/4:ℝ)^side n

theorem flat (hk : valid (Mode n P) k) (hβ : 0 < β) (hr : Quiet c n k β)
    (hu : control c n k β) (hn : (8*Real.pi+1)*residual β n ≤ (3/4:ℝ)^side n) :
    Flat c n k β := by
  intro t u i
  have he := add_le_add ((quiet c hk hr hβ t u).trans (slope_residual n hβ))
    (stiffness_of_control c hk hβ hu i)
  exact he.trans (by linarith)

end Wake
end Plaquette
