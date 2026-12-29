module

public import Plaquette.WakeTime
public import Plaquette.WakeBound
public import Plaquette.SillHot
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Full two-angle normal estimate for the same fixed Hamiltonians and fillings. -/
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

open Square Alcove
set_option synthInstance.maxSize 4096
variable {r m q u : ℕ} {U d g lam μ β : ℝ} {l : Local.Levels}
    {c : Cell (Orb r m) (Inside r m q) (Channel m q)}

theorem canonical_flat (h : Local.Matches l U d) (hl : |lam| ≤ 11/10) (hg : 0 ≤ g)
    (hβ : 0 < β) (hb : β*g^2 ≤ threshold r m q) (μ : ℝ) :
    ∀ᶠ n in atTop, ∀ k : ℕ, Track.Tide.Range n r m k →
      Flat (model r m q U d g lam μ) n (some k) β := by
  filter_upwards [Wake.fixed h hl hg hβ.le hb μ,Alcove.fixed h hl hg hβ.le hb μ,
    late β] with n hf he hn k hk
  have hv := Bank.charge_ok hk.ok
  exact flat _ hv hβ (hf k hk.in_band hv) (he k hk.in_band hv) hn

theorem open_flat {γ : ℝ} (h : Local.Matches l U d) (hl : |lam| ≤ 11/10)
    (hγ : |γ| ≤ 201/500) (hg : 0 ≤ g) (hβ : 0 < β) (hb : β*g^2 ≤ threshold r m q) :
    ∀ᶠ n in atTop, Flat (model r m q U d g lam (Local.potential l U d g γ)) n none β := by
  filter_upwards [late β] with n hn
  exact flat _ (Bank.full_ok _) hβ (open_window h hl hγ hg hβ.le hb n)
    (scaled_control h hl hγ hg hβ.le hb n) hn

end Wake
end Plaquette

namespace Plaquette.Square
open Filter Topology Track Tide
set_option synthInstance.maxSize 4096

theorem canonical_normal (r m q : ℕ) (U d : ℝ) (hu : 3/2 ≤ U) (hU : U ≤ 3)
    (hd : -(1/10) ≤ d) (hD : d ≤ 13/20)
    {g lam β : ℝ} (hg : 0 ≤ g) (hl : |lam| ≤ 11/10)
    (hβ : 0 < β) (hb : β*g^2 ≤ threshold r m q) :
    let c := model r m q U d g lam 0
    0 < threshold r m q ∧ Hot c β ∧
    ∀ᶠ n in atTop, ∀ k : ℕ, Tide.Range n r m k → Wake.Flat c n (some k) β := by
  obtain ⟨l,h⟩ := Local.exists_levels ((Local.box_eq _ _).mpr ⟨hu,hU,hd,hD⟩)
  exact ⟨threshold_pos ..,scaled_hot h hl hg hβ hb _,Wake.canonical_flat h hl hg hβ hb _⟩

end Plaquette.Square
