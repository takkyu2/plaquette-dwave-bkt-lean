module

public import Plaquette.EndCompare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Sufficient fixed-sector tests for the subdivided four-site array; the angular estimates on the even sublattice are established in downstream modules, while the discarded complement is controlled unconditionally. -/
@[expose] public section
noncomputable section
open Finset Filter Topology
namespace Plaquette
namespace PairLimit
open Harmonic


open Flux Square
variable {r m q : ℕ} {l : Local.Levels} {U d lam γ g β b τ K : ℝ}
set_option synthInstance.maxSize 4096

open _root_.Plaquette.Odd
theorem variance_test (hl : Local.Matches l U d)
    (hlam : |lam| ≤ 11/10) (hγ : |γ| ≤ 201/500)
    (hg : 0 ≤ g) (hg' : g ≤ threshold r m q b τ)
    (hβ : 0 < β) (hb : β*g^2 ≤ b) (ht : 0 < τ) (ht' : τ < 1) (hK : 0 < K)
    (he : ∀ j, Tendsto (fun n => closedRatio (model r m q U d g lam (Local.potential l U d g γ))
      none β n (twice j)) atTop (𝓝 (shape K j))) (a : Bool) :
    let c := model r m q U d g lam (Local.potential l U d g γ)
    Tendsto (fun n => β * stiffness c n none β a) atTop (𝓝 (variance K)) ∧
      0 < variance K :=
  response_limit _ (fun _ => none) (fun _ _ h => by contradiction) hβ hK
    (closed_vanish hl hlam hγ hg hg' hβ.le hb ht ht') he a

theorem unit_test (hl : Local.Matches l U d)
    (hlam : |lam| ≤ 11/10) (hγ : |γ| ≤ 201/500)
    (hg : 0 ≤ g) (hg' : g ≤ threshold r m q b τ)
    (hβ : 0 < β) (hb : β*g^2 ≤ b) (ht : 0 < τ) (ht' : τ < 1)
    (a : Bool) (j : Winding) (hj : j a = 1) {v : ℝ} (hv : 0 < v)
    (hc : Covers (fun n => closedRatio (model r m q U d g lam (Local.potential l U d g γ)) none β n) j v) :
    let c := model r m q U d g lam (Local.potential l U d g γ)
    ∀ᶠ n in atTop, least (bare c β)*(v/2) < β * stiffness c n none β a :=
  response_positive _ (fun _ => none) (fun _ _ h => by contradiction) hβ a
    (closed_vanish hl hlam hγ hg hg' hβ.le hb ht ht') j hj hv hc

theorem source_test (hl : Local.Matches l U d)
    (hlam : |lam| ≤ 11/10) (hγ : |γ| ≤ 201/500)
    (hg : 0 ≤ g) (hg' : g ≤ threshold r m q b τ)
    (hβ : 0 < β) (hb : β*g^2 ≤ b) (ht : 0 < τ) (ht' : τ < 1)
    (u w : ℕ → Fin 4 → Square.Orb r m) (x y : ∀ n, Site n)
    {v : ℝ} (hv : 0 < v)
    (hc : Covers (fun n => pairRatio (model r m q U d g lam (Local.potential l U d g γ)) none β
          (u n) (w n) (x n) (y n)) 0 v) :
    let c := model r m q U d g lam (Local.potential l U d g γ)
    ∀ᶠ n in atTop, least (bare c β)*(v/2) < corr c none β (u n) (w n) (x n) (y n) :=
  pair_positive _ (fun _ => none) (fun _ _ h => by contradiction) hβ.le u w x y
    (pair_vanish hl hlam hγ hg hg' hβ.le hb ht ht' u w x y) hv hc

end PairLimit
end Plaquette
