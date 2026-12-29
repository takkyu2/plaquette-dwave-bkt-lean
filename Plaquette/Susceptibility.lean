module

public import Plaquette.Response
public import Plaquette.Window
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! A two-sided, volume-independent bound for the true curvature on
the weak hopping scale, also at the cold end of the window. -/
@[expose] public section
noncomputable section
namespace Plaquette
namespace Flux

variable {P I E : Type} [Fintype P] [DecidableEq P] [Fintype I] [Fintype E]
  (c : Cell P I E) (n : ℕ) (i : Bool) {β p : ℝ}

def curvature (p : ℝ) := 12 * (1 + 5*p)^2

theorem curvature_nonneg (p : ℝ) : 0 ≤ curvature p := by unfold curvature; positivity

theorem curvature_bound (hβ : 0 < β) (hp : 0 ≤ p)
    (hc : lowerCurvature (fun x => Real.log (realZ c n β i x)) p)
    (ht : tube c n β i p) :
    |stiffness c n none β i| ≤ β⁻¹ * curvature p := by
  have hk : valid (Mode n P) none := by intro j e; contradiction
  have hz := Z_pos c hk β
  have hh := derivatives c n β i hp hc ht 0 2
  rw [show 2 = 1 + 1 by rfl,iteratedDeriv_succ,iteratedDeriv_one,
    Complex.ofReal_zero,realZ,Complex.ofReal_zero,phaseZ_zero,Complex.ofReal_re] at hh
  rw [stiffness_eq c n none β i hk,abs_mul,abs_neg,abs_inv,abs_of_pos hβ,
    abs_div,abs_of_pos hz]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hβ.le)
  rw [div_le_iff₀ hz]
  refine ((Complex.abs_re_le_norm _).trans hh).trans_eq ?_
  norm_num [Nat.factorial,curvature,radius,div_pow]
  ring

theorem variation_bound (hβ : 0 < β) (hp : 0 ≤ p)
    (hc : lowerCurvature (fun x => Real.log (realZ c n β i x)) p)
    (a : ℝ) {t : ℝ} (ht : |t| ≤ 4*Real.pi) :
    |free c n none β i (a+t) - free c n none β i a| ≤ β⁻¹ * (4*|t| * p) := by
  rw [free,free,← mul_sub,abs_mul,abs_neg,abs_inv,abs_of_pos hβ]
  exact mul_le_mul_of_nonneg_left (log_change c n β i hp hc a ht) (inv_nonneg.mpr hβ.le)

end Flux

namespace Square
open Flux
set_option synthInstance.maxSize 4096
variable {U d β g lam γ : ℝ} {l : Local.Levels}

theorem response (h : Local.Matches l U d)
    (r m q : ℕ) (hlam : |lam| ≤ 11/10) (hγ : |γ| ≤ 201/500) (hg : 0 ≤ g) (hg' : g ≤ 1)
    (hβ : 0 < β) (hb : 1 ≤ β*g^2) (hb' : β*g^2 ≤ 2) (n : ℕ) (i : Bool) :
    let c := model r m q U d g lam (Local.potential l U d g γ)
    let p := fixedCost r m q 2
    |stiffness c n none β i| ≤ g^2 * curvature p ∧
    (∀ (a t : ℝ), |t| ≤ 4*Real.pi →
      |free c n none β i (a+t) - free c n none β i a| ≤ g^2 * (4*|t| * p)) := by
  intro c p
  let μ := Local.potential l U d g γ
  let k := pCost r m q g lam (Local.mu l.X l.Y - μ) β
  have hk : 0 ≤ k := pCost_nonneg hβ.le _ _ _ _ _ _
  have hk' : k ≤ p := window_cost h r m q hlam hγ hg hg' hβ.le hb'
  have hu : β⁻¹ ≤ g^2 := (inv_le_iff_one_le_mul₀ hβ).mpr (by rwa [mul_comm])
  have hc : lowerCurvature (fun x => Real.log (realZ c n β i x)) k :=
    semiconvex h hβ.le n r m q g lam μ i
  have ht : tube c n β i k := fun _ hz => strip h hβ.le n r m q g lam μ i hz
  constructor
  · refine (curvature_bound c n i hβ hk hc ht).trans
      (mul_le_mul hu ?_ (curvature_nonneg k) (sq_nonneg _))
    unfold curvature
    gcongr
  · intro a t h'
    refine (variation_bound c n i hβ hk hc a h').trans ?_
    gcongr

theorem square_stiffness_upper (r m q : ℕ) (U d : ℝ) (hu : 3/2 ≤ U) (hU : U ≤ 3)
    (hd : -(1/10) ≤ d) (hD : d ≤ 13/20) :
    let p := fixedCost r m q 2
    ∃ l : Local.Levels, Local.Matches l U d ∧
      ∀ (g lam γ β : ℝ), 0 ≤ g → g ≤ 1 → |lam| ≤ 11/10 → |γ| ≤ 201/500 →
      0 < β → 1 ≤ β*g^2 → β*g^2 ≤ 2 →
      let c := model r m q U d g lam (Local.potential l U d g γ)
      ∀ (n : ℕ) (i : Bool), |stiffness c n none β i| ≤ g^2 * curvature p ∧
      ∀ (a t : ℝ), |t| ≤ 4*Real.pi →
        |free c n none β i (a+t) - free c n none β i a| ≤ g^2 * (4*|t| * p) := by
  obtain ⟨l,h⟩ := Local.exists_levels ((Local.box_eq _ _).mpr ⟨hu,hU,hd,hD⟩)
  intro p
  exact ⟨l,h,fun _ _ _ _ hg hg' hl hγ hβ hb hb' => response h r m q hl hγ hg hg' hβ hb hb'⟩

end Square
end Plaquette
