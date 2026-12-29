module

public import Plaquette.Polydisc
public import Plaquette.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! An explicit high-temperature test independent of g and the volume. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Square
set_option synthInstance.maxSize 4096

def threshold (r m q : ℕ) := 1 / (4194304 * (1 + sizeCost r m q ^ 2))

theorem threshold_pos (r m q : ℕ) : 0 < threshold r m q := by
  unfold threshold
  positivity

theorem small_scale {r m q : ℕ} {b : ℝ} (h : b ≤ threshold r m q) (hb : 0 ≤ b) :
    b ≤ 1/4194304 ∧ b * sizeCost r m q ^ 2 ≤ 1/4194304 := by
  rw [threshold,le_div_iff₀ (by positivity)] at h
  constructor <;> linarith [mul_nonneg hb (sq_nonneg (sizeCost r m q))]

theorem budget_value (r m q : ℕ) (U d g lam μ : ℝ) :
    budget (model r m q U d g lam μ) = halfBudget m q g lam := by
  have he (b : Bool) (a : Channel m q) :
      ((model r m q U d g lam μ).outer b a).2.2 = lam * weak m g := by
    rcases a with ⟨u,k,i,v⟩; rfl
  simp only [budget,he,sum_const,card_univ,nsmul_eq_mul,Fintype.card_bool,
    halfBudget,Nat.cast_ofNat]
  ring

theorem budget_vs_size {lam g : ℝ} (r m q : ℕ) (U d μ : ℝ)
    (hl : |lam| ≤ 11/10) (hg : 0 ≤ g) :
    1048576 * budget (model r m q U d g lam μ) ≤ g * sizeCost r m q := by
  have ha : 0 ≤ innerBudget r m q g lam := by unfold innerBudget; positivity
  have he := contact_mono r m q
    (show |lam| ≤ |(11:ℝ)/10| by rw [abs_of_pos (by norm_num : (0:ℝ)<11/10)]; exact hl)
    (show |(0:ℝ)| ≤ |(148:ℝ)| by norm_num)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he hg)
  have hs := scale_identity r m q g lam 0
  rw [abs_of_nonneg hg] at hs
  rw [budget_value,← hs,zero_mul,contact,outerBudget]
  simp only [abs_zero]
  linarith

theorem large_time {β : ℝ} (h : 2097152 ≤ β) :
    1024 * Real.exp (-(β*Local.gap/2)) ≤ 1/8 := by
  rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  unfold Local.gap
  linarith [Real.add_one_le_exp (β * (11/1000) / 2)]

variable {U d g lam γ β : ℝ} {l : Local.Levels} {r m q : ℕ}

theorem scaled_control (h : Local.Matches l U d) (hl : |lam| ≤ 11/10)
    (hγ : |γ| ≤ 201/500) (hg : 0 ≤ g) (hβ : 0 ≤ β) (hb : β*g^2 ≤ threshold r m q)
    (n : ℕ) :
    control (model r m q U d g lam (Local.potential l U d g γ)) n none β := by
  have hb' := mul_nonneg hβ (sq_nonneg g)
  obtain ⟨h₁,h₂⟩ := small_scale hb hb'
  rcases le_total β 2097152 with ht|ht
  · apply elementary_control _ _ _ hβ
    have hu : β*g*sizeCost r m q ≤ 1 := by
      have hm := mul_le_mul ht h₂ (mul_nonneg hb' (sq_nonneg _)) (by norm_num)
      nlinarith [sq_nonneg (β*g*sizeCost r m q - 1)]
    have hv := mul_le_mul_of_nonneg_left
      (budget_vs_size r m q U d (Local.potential l U d g γ) hl hg) hβ
    unfold Net.hot
    linarith
  · have hg' : g ≤ 1 := by
      nlinarith [mul_le_mul_of_nonneg_right ht (sq_nonneg g)]
    intro x s w a
    refine control_quadratic h hβ ?_ n (x := x) (s := s) (w := w) (a := a)
    have he := energy_scale h r m q hl hγ hg hg' hβ hb
    have hf := (small_scale (le_refl (threshold r m q)) (threshold_pos r m q).le).2
    have hm := he.trans hf
    have hl' := large_time ht
    unfold payment Local.gap
    unfold Local.gap at hl'
    linarith

end Square
end Plaquette
