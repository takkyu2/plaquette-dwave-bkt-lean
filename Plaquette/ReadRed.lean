module

public import Plaquette.ESum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Only the Laurent coefficients in the allowed divergence class need a local expansion. No relative bound at nonzero winding is needed. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Odd
open scoped symmDiff
open Matrix Tensor Square Net NormedSpace
set_option synthInstance.maxSize 4096
variable {n r m q : ℕ} {l : Local.Levels} {U d g lam μ β : ℝ}
    {C : Board (Labels n r m) n}
variable {τ b γ : ℝ}
open Flux Harmonic

open scoped Classical
open Veil Seed.Coat Coarse.Choices Filter Topology
variable {a K L : ℝ} {F G : Errors n} {x y : Site n} {D : ℕ}
  {c : Cell (Square.Orb r m) (Inside r m q) (Channel m q)} {B : Sq (RealIndex n r m)}

def Draw (a L : ℝ) (x y : Site n) (F : Errors n) (f : Current n → ℝ) : Prop :=
  ∀ j, Source x y j → f j = L * reference a F j

theorem Draw.cut (h : Draw a L x y F (coeff c none β B)) (ha : Big a)
    (hf : Seed.Coat.budget a F) (hw : ∀ j, coeff c none β B j ≠ 0 → Source x y j)
    (w : Winding) :
    cutRecord c n β B (twice w) = L * exactSum a (packet F) x y w := by
  apply HasSum.tsum_eq
  refine ((current_has hf ha x y w).mul_left L).congr_fun fun j => ?_
  by_cases hs : Source x y j.val
  · by_cases hc : Clear (stains j.val) <;> simp [cutCoeff,h _ hs,hs,hc]
  have hh : coeff c none β B j.val = 0 := Classical.byContradiction fun he => hs (hw _ he)
  simp [cutCoeff,hh,hs]

theorem grand (n r m : ℕ) : valid (Mode n (Square.Orb r m)) none := fun _ he => by contradiction

def scale (c : Cell (Square.Orb r m) (Inside r m q) (Channel m q)) (n : ℕ) (β L : ℝ) :=
  L / Z none (H c n) β / emptyW c none β n 0

theorem Draw.bound (hl : Local.Matches l U d) (hlam : |lam| ≤ 11/10) (hγ : |γ| ≤ 201/500)
    (hg : 0 ≤ g) (hg' : g ≤ threshold r m q b cap) (hβ : 0 ≤ β) (hb : β*g^2 ≤ b)
    (ha : Big a) (hf : Seed.Coat.budget a F) (hB : Test B) (w : Winding) :
    let c := model r m q U d g lam (Local.potential l U d g γ)
    Draw a (K*L) x y F (coeff c none β B) →
    (∀ j, coeff c none β B j ≠ 0 → Source x y j) →
    |Harmonic.joint c none β B (twice w) / emptyW c none β n 0 -
      K * (scale c n β L * exactSum a (packet F) x y w)| ≤
      prefactor (bare c β) * Veil.loss n := by
  intro c h hw
  have hp : placed c none β B (fun i => Flux.chart i ⬝ᵥ ((2:ℝ) • Height.source x y)) :=
    fun j hj i => by rw [Height.out_as_net,show Height.net (Height.realJ j) = _ from hw j hj]
  rw [show K * (scale c n β L * exactSum a (packet F) x y w) =
    cutRecord c n β B (twice w) / Z none (H c n) β / emptyW c none β n 0 by
      rw [h.cut ha hf hw,scale];ring]
  exact cut_ratio hl hlam hγ hg hg' hβ hb n (twice w) B hB _ hp


end Odd
end Plaquette
