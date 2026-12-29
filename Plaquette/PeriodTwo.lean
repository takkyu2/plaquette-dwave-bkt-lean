module

public import Plaquette.RimAngle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Exponential approach to charge-two periodicity, simultaneously at all real angles, for the electrons in the subdivided four-site array. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Odd
open scoped symmDiff

open Tensor Square Net NormedSpace
set_option synthInstance.maxSize 4096
variable {n r m q : ℕ} {l : Local.Levels} {U d g lam μ β : ℝ}
    {C : Board (Labels n r m) n}

variable {τ b γ : ℝ}

open Flux
theorem square_period (hl : Local.Matches l U d)
    (hlam : |lam| ≤ 11/10) (hγ : |γ| ≤ 201/500)
    (hg : 0 ≤ g) (hg' : g ≤ threshold r m q b τ)
    (hβ : 0 ≤ β) (hb : β*g^2 ≤ b) (ht : 0 < τ) (ht' : τ ≤ 1)
    (n : ℕ) (a : Bool) (t : ℝ) :
    let c := model r m q U d g lam (Local.potential l U d g γ)
    |realZ c n β a (t+2*Real.pi) - realZ c n β a t| ≤ 4 * τ^side n * realZ c n β a t := by
  intro c
  let : Nonempty (RealIndex n r m) := ⟨∅, Or.inl rfl⟩
  have h : Physical (painted c n a t) q U d g lam (Local.potential l U d g γ) :=
    painted_physical n r m q U d g lam _ a t
  have ht₁ := h.rim_bound hl hlam hγ hg hg' hβ hb ht ht' a
  rw [Board.value,Board.value,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    rim_trace,plain,logtrace,← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at ht₁
  linarith

theorem log_side {x y p : ℝ} (hx : 0 < x) (hy : 0 < y) (h : |x-y| ≤ p*y) :
    Real.log x - Real.log y ≤ p := by
  rw [← Real.log_div hx.ne' hy.ne']
  refine (Real.log_le_sub_one_of_pos (div_pos hx hy)).trans ?_
  rw [sub_le_iff_le_add,div_le_iff₀ hy]
  linarith [(le_abs_self _).trans h]

theorem log_period (hl : Local.Matches l U d)
    (hlam : |lam| ≤ 11/10) (hγ : |γ| ≤ 201/500)
    (hg : 0 ≤ g) (hg' : g ≤ threshold r m q b τ)
    (hβ : 0 ≤ β) (hb : β*g^2 ≤ b) (ht : 0 < τ) (ht' : τ ≤ 1)
    (n : ℕ) (a : Bool) (t : ℝ) :
    let c := model r m q U d g lam (Local.potential l U d g γ)
    |Real.log (realZ c n β a (t+2*Real.pi)) - Real.log (realZ c n β a t)| ≤
      4 * τ^side n := by
  intro c
  have h := square_period hl hlam hγ hg hg' hβ hb ht ht' n a
  have hk := h (t+2*Real.pi)
  dsimp only at hk
  rw [show t+2*Real.pi+2*Real.pi = t+4*Real.pi by ring,periodic] at hk
  refine abs_le.mpr ⟨?_,log_side (real_pos _ _ _ _ _) (real_pos _ _ _ _ _) (h t)⟩
  linarith [log_side (real_pos c n β a t) (real_pos c n β a _) hk]

theorem charge_two (r m q : ℕ) (hb : 0 ≤ b) (ht : 0 < τ) (ht' : τ ≤ 1)
    (U d : ℝ) (hu : 3/2 ≤ U) (hU : U ≤ 3) (hd : -(1/10) ≤ d) (hD : d ≤ 13/20) :
    0 < threshold r m q b τ ∧
    ∃ l : Local.Levels, Local.Matches l U d ∧
      ∀ (g lam γ β : ℝ), 0 ≤ g → g ≤ threshold r m q b τ → |lam| ≤ 11/10 → |γ| ≤ 201/500 →
      0 < β → β*g^2 ≤ b →
      let c := model r m q U d g lam (Local.potential l U d g γ)
      ∀ (n : ℕ) (a : Bool) (t : ℝ),
        |free c n none β a (t+2*Real.pi) - free c n none β a t| ≤ 4 * τ^side n / β := by
  obtain ⟨l,h⟩ := Local.exists_levels ((Local.box_eq _ _).mpr ⟨hu,hU,hd,hD⟩)
  refine ⟨threshold_pos _ _ _ hb ht ht',l,h,?_⟩
  intro g lam γ β hg hg' hlam hγ hβ h c n a t
  have hl := log_period (l:=l) ‹Local.Matches l U d› hlam hγ hg hg' hβ.le h ht ht' n a t
  rw [free,free,← mul_sub,abs_mul,abs_neg,abs_inv,abs_of_pos hβ,← div_eq_inv_mul]
  exact div_le_div_of_nonneg_right hl hβ.le

end Odd
end Plaquette
