module

public import Plaquette.FluxLaw
public import Plaquette.StrongGauge
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Expectation of a twisted electronic hopping is small uniformly at
every real background angle, also for the enlarged cosh weights. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Square
open Tensor Flux
set_option synthInstance.maxSize 4096

variable {n r m q : ℕ} {U d g lam μ β : ℝ} {l : Local.Levels}

theorem axis_bound (e : Bond n) (r m q : ℕ) (U d g lam μ : ℝ) (i : Bool) (t : ℝ) :
    Across (doubled n r m) e (axis (model r m q U d g lam μ) i t e)
      (4 * halfBudget m q g lam) := by
  have he := forward e r m q U d g lam μ (Complex.exp (angle (weight i e) t))
  have hz : ‖Complex.exp (angle (weight i e) t)‖ = 1 := by
    rw [angle,← Complex.ofReal_mul,Complex.norm_exp_ofReal_mul_I]
  rw [hz] at he
  exact (he.add he.tr).mono (by apply le_of_eq; ring)

theorem axis_cost (h : Local.Matches l U d) (hβ : 0 ≤ β)
    (r m q : ℕ) (g lam μ : ℝ) (i : Bool) (t : ℝ) {s : ℝ} (hs : |s| ≤ 4)
    (e : Bond n) :
    let c := model r m q U d g lam μ
    β * |Gibbs.avg ((-β) • shell c n i t s) (axis c i t e)| ≤
      pCost r m q g lam (Local.mu l.X l.Y - μ) β := by
  intro c
  let : Nonempty (RealIndex n r m) := ⟨∅, Or.inl rfl⟩
  let f := doubled n r m
  let V (e : Bond n) := Real.cosh (s*weight i e) • axis c i t e
  have hv (e : Bond n) : Across f e (V e) (outerBudget m q g lam) := by
    refine ((axis_bound e r m q U d g lam μ i t).smul _).mono ?_
    have hp := half_nonneg m q g lam
    unfold outerBudget
    linarith [mul_le_mul_of_nonneg_right (cosh_small (small hs i e)) hp]
  have he : shell c n i t s = center f q U d g lam μ + ∑ e, V e := by
    rw [center,doubled_op]; rfl
  have hu : 4 * halfBudget m q g lam ≤ (1/65536) *
      contact r m q g lam (Local.mu l.X l.Y - μ) := by
    have hc := contact_le r m q g lam (Local.mu l.X l.Y - μ)
    unfold outerBudget at hc
    linarith
  have hi := touch h hβ hv he (symm_shell c n i t s)
    (axis_bound e r m q U d g lam μ i t) (by norm_num : (0:ℝ) ≤ 1/65536) hu
  exact hi.trans_eq (by rw [pCost]; ring)

theorem cost_sum (h : Local.Matches l U d) (hβ : 0 ≤ β)
    (n r m q : ℕ) (g lam μ : ℝ) (i : Bool) (t s : ℝ) {v : ℝ} (hv : |v| ≤ 4)
    {u : Bond n → ℝ} (hu : ∀ e, |u e| ≤ (s*weight i e)^2) :
    let c := model r m q U d g lam μ
    Gibbs.avg ((-β) • shell c n i t v)
      ((-β) • ∑ e, u e • axis c i t e) ≤
      (s^2/2) * pCost r m q g lam (Local.mu l.X l.Y - μ) β := by
  intro c
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (weight_total s i n)
    (pCost_nonneg hβ _ _ _ _ _ _))
  rw [map_smul,map_sum,smul_eq_mul,Finset.mul_sum,Finset.sum_mul]
  refine sum_le_sum fun e _ => ?_
  rw [map_smul,smul_eq_mul]
  refine (le_abs_self _).trans ?_
  rw [abs_mul,abs_neg,abs_of_nonneg hβ,abs_mul,mul_left_comm]
  exact mul_le_mul (hu e) (axis_cost h hβ _ _ _ _ _ _ _ _ hv e) (by positivity) (sq_nonneg _)

end Square
end Plaquette
