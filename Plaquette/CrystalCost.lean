module

public import Plaquette.Temperature
public import Plaquette.Tangent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Endpoint bounds for bond perturbations of the electronic pressure. -/
@[expose] public section
noncomputable section
open Matrix Finset NormedSpace
namespace Plaquette
namespace Square
open Tensor
set_option synthInstance.maxSize 4096

variable {n r m q : ℕ} {τ : Type} [Fintype τ] [DecidableEq τ]
    (f : Amplify (Space n r m) τ) {U d g lam μ β : ℝ}
    {l : Local.Levels} {t : Bond n → ℝ} {B : Bond n → Sq τ}

def available (m q : ℕ) (g lam : ℝ) := 131072 * halfBudget m q g lam

theorem upper_budget (m q : ℕ) (g lam : ℝ) :
    available m q g lam ≤ outerBudget m q g lam := by
  unfold available outerBudget
  linarith [half_nonneg m q g lam]

theorem corrected {q : ℕ} (U d μ : ℝ)
    (hb : ∀ e, Across f e (B e) (t e * available m q g lam))
    (ht : ∀ e, t e ≤ 1) (e : Bond n) :
    Across f e (physical f q U d g lam μ e + B e) (outerBudget m q g lam) := by
  refine ((physical_across f q U d g lam μ e).add (hb e)).mono ?_
  have ha := half_nonneg m q g lam
  unfold available outerBudget
  nlinarith [mul_le_mul_of_nonneg_right (ht e) ha]

theorem unmodified (q : ℕ) (U d g lam μ : ℝ) (e : Bond n) :
    Across f e (physical f q U d g lam μ e) (outerBudget m q g lam) := by
  refine (physical_across f q U d g lam μ e).mono ?_
  unfold outerBudget
  linarith [half_nonneg m q g lam]

theorem op_symm {A : Op (Modes n r m)} (h : A.IsSymm) : (f.op A).IsSymm := by
  rw [IsSymm,← f.adj,h.eq]

theorem compare_pressure [Nonempty τ] (h : Local.Matches l U d) (hβ : 0 ≤ β)
    (μ : ℝ) (hb : ∀ e, Across f e (B e) (t e * available m q g lam))
    (ht : ∀ e, 0 ≤ t e) (ht' : ∀ e, t e ≤ 1) (hs : (∑ e, B e).IsSymm) :
    let Y := f.op (H (model r m q U d g lam μ) n)
    let p := payment β (contact r m q g lam (Local.mu l.X l.Y - μ))
    (exp ((-β) • (Y + ∑ e, B e))).trace ≤
      Real.exp ((∑ e, t e) * p) * (exp ((-β) • Y)).trace := by
  intro Y p
  have h₀ : Y.IsSymm := op_symm f (H_symm _ _)
  have h₁ := h₀.add hs
  have hy : Y + ∑ e, B e =
      center f q U d g lam μ + ∑ e, (physical f q U d g lam μ e + B e) := by
    rw [sum_add_distrib,← add_assoc,← physical_eq]
  refine Gibbs.endpoint (h₁.smul _) (h₀.smul _) ?_
  let ω := Gibbs.avg ((-β) • (Y + ∑ e, B e))
  rw [smul_add,add_sub_cancel_left,← smul_add,map_smul,map_sum,smul_eq_mul,Finset.mul_sum,Finset.sum_mul]
  refine sum_le_sum fun e _ => ?_
  have he := touch h hβ (corrected f U d μ hb ht') hy h₁ (hb e) (ht e)
    (mul_le_mul_of_nonneg_left ((upper_budget _ _ _ _).trans (contact_le _ _ _ _ _ _)) (ht e))
  exact (show -β * ω (B e) ≤ β * |ω (B e)| by
    rw [neg_mul,← mul_neg]; exact mul_le_mul_of_nonneg_left (neg_le_abs _) hβ).trans he

theorem escape_full (h : Local.Matches l U d) (hβ : 0 ≤ β) (n r m q : ℕ) (g lam μ : ℝ)
    (x : Site n) (z : Face r m) :
    let b := contact r m q g lam (Local.mu l.X l.Y - μ)
    β * Local.gap * thermal none (H (model r m q U d g lam μ) n) β
      (Wedge.embed (place x z) (Local.high l)) ≤
      16 * β * b^2 / Local.gap + 1024 * Real.exp (-(β * Local.gap / 2)) := by
  let : Nonempty (Sector (Modes n r m) none) := ⟨∅, Or.inl rfl⟩
  let φ := Amplify.grand (Modes n r m)
  exact escape h hβ (unmodified φ q U d g lam μ) (physical_eq φ q U d g lam μ)
    (op_symm φ (H_symm _ _)) x z

end Square
end Plaquette
