module

public import Plaquette.SectorBound
public import Plaquette.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The common exponential envelope for winding sectors remains fixed throughout the weak-hopping window. -/
@[expose] public section
noncomputable section
open Finset Filter Topology
namespace Plaquette
namespace Harmonic


open Flux Square
set_option synthInstance.maxSize 4096

theorem allowance_mono {p q : ℝ} (hp : p ≤ q) : allowance p ≤ allowance q := by
  unfold allowance
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left hp (by positivity))) (by norm_num)

theorem square_wind (r m q : ℕ) (b : ℝ)
    (U d : ℝ) (hu : 3/2 ≤ U) (hU : U ≤ 3) (hd : -(1/10) ≤ d) (hD : d ≤ 13/20) :
    ∃ l : Local.Levels, Local.Matches l U d ∧
      ∀ (g lam γ β : ℝ), 0 ≤ g → g ≤ 1 → |lam| ≤ 11/10 → |γ| ≤ 201/500 →
      0 ≤ β → β*g^2 ≤ b →
      let c := model r m q U d g lam (Local.potential l U d g γ)
      ∀ (n : ℕ) (i : Bool) (w : ℤ),
        |proportion (n:=n) c none β i w| ≤
          allowance (fixedCost r m q b) * Real.exp (-2*|(w:ℝ)|) := by
  obtain ⟨l,h⟩ := Local.exists_levels ((Local.box_eq _ _).mpr ⟨hu,hU,hd,hD⟩)
  refine ⟨l,h,?_⟩
  intro g lam γ β hg hg' hlam hγ hβ hb c n i w
  let μ := Local.potential l U d g γ
  let p := pCost r m q g lam (Local.mu l.X l.Y - μ) β
  have hc : lowerCurvature (fun t => Real.log (amount c n none β i t)) p :=
    Square.semiconvex h hβ n r m q g lam μ i
  have ht : tube_bound c n none β i p := fun _ hz => Square.strip h hβ n r m q g lam μ i hz
  exact (coefficient_cost c n none β i (by intro j e; contradiction) (pCost_nonneg hβ _ _ _ _ _ _) hc ht w).trans
    (mul_le_mul_of_nonneg_right (allowance_mono (window_cost h r m q hlam hγ hg hg' hβ hb))
      (Real.exp_pos _).le)

end Harmonic
end Plaquette
