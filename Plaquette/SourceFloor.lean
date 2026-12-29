module

public import Plaquette.EndTest
public import Plaquette.TerminalScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The power bound from a single sector price and the cancellation of the Gaussian sum in the fixed-distance limit. -/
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

def floorPrice (A K C D R : ℝ) := A * Real.exp (-D/(2*K)) * (1+R)^(-(C/(2*K)))

theorem floor_pos {A K : ℝ} (C D : ℝ) {R : ℝ} (hR : 0 ≤ R) (hA : 0 < A) :
    0 < floorPrice A K C D R := by
  unfold floorPrice
  positivity

theorem price {A K C D R E : ℝ} (hR : 0 ≤ R) (hK : 0 < K) (hA : 0 ≤ A)
    (he : E ≤ D+C*Real.log (1+R)) :
    floorPrice A K C D R ≤ A * Real.exp (-E/(2*K)) := by
  rw [floorPrice,Real.rpow_def_of_pos (show 0 < 1+R by linarith),mul_assoc,← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hA
  rw [show -D/(2*K) + Real.log (1+R) * -(C/(2*K)) =
    -(D+C*Real.log (1+R))/(2*K) by ring]
  exact div_le_div_of_nonneg_right (neg_le_neg he) (by positivity)

theorem source_power (hl : Local.Matches l U d)
    (hlam : |lam| ≤ 11/10) (hγ : |γ| ≤ 201/500)
    (hg : 0 ≤ g) (hg' : g ≤ threshold r m q b τ)
    (hβ : 0 < β) (hb : β*g^2 ≤ b) (ht : 0 < τ) (ht' : τ < 1) (hK : 0 < K)
    (u w : ℕ → Fin 4 → Square.Orb r m) (x y : ∀ n, Site n)
    {A C D R : ℝ} (hR : 0 ≤ R) (hA : 0 < A)
    (he : ∀ j, ∀ᶠ n in atTop, 0 ≤ pairRatio (model r m q U d g lam (Local.potential l U d g γ)) none β (u n) (w n) (x n) (y n) (twice j))
    (hp : ∀ᶠ n in atTop, ∃ E, E ≤ D+C*Real.log (1+R) ∧
      A * Real.exp (-E/(2*K)) ≤ pairRatio (model r m q U d g lam (Local.potential l U d g γ)) none β (u n) (w n) (x n) (y n) (twice 0)) :
    let c := model r m q U d g lam (Local.potential l U d g γ)
    ∀ᶠ n in atTop, least (bare c β) * (A * Real.exp (-D/(2*K))/2) *
      (1+R)^(-(C/(2*K))) < corr c none β (u n) (w n) (x n) (y n) := by
  have hc : Covers (fun n => pairRatio (model r m q U d g lam (Local.potential l U d g γ)) none β (u n) (w n) (x n) (y n)) 0 (floorPrice A K C D R) := by
    refine ⟨he,hp.mono ?_⟩
    rintro n ⟨E,hE,h⟩
    exact (price hR hK hA.le hE).trans h
  have ht₁ := source_test hl hlam hγ hg hg' hβ hb ht ht' u w x y (floor_pos C D hR hA) hc
  refine ht₁.mono fun n hn => lt_of_eq_of_lt ?_ hn
  unfold floorPrice
  ring

theorem pair_cancel (hl : Local.Matches l U d)
    (hlam : |lam| ≤ 11/10) (hγ : |γ| ≤ 201/500)
    (hg : 0 ≤ g) (hg' : g ≤ threshold r m q b τ)
    (hβ : 0 < β) (hb : β*g^2 ≤ b) (ht : 0 < τ) (ht' : τ < 1) (hK : 0 < K)
    (u w : ℕ → Fin 4 → Square.Orb r m) (x y : ∀ n, Site n) {F : ℝ}
    (he : ∀ j, Tendsto (fun n => closedRatio (model r m q U d g lam (Local.potential l U d g γ)) none β n
      (twice j)) atTop (𝓝 (shape K j)))
    (hp : ∀ j, Tendsto (fun n => pairRatio (model r m q U d g lam (Local.potential l U d g γ)) none β (u n) (w n) (x n) (y n)
      (twice j)) atTop (𝓝 (F * shape K j))) :
    let c := model r m q U d g lam (Local.potential l U d g γ)
    Tendsto (fun n => corr c none β (u n) (w n) (x n) (y n)) atTop (𝓝 F) := by
  let c := model r m q U d g lam (Local.potential l U d g γ)
  have hk (n : ℕ) : valid (Mode n (Square.Orb r m)) none := fun _ h => by contradiction
  have h : Envelope (fun n => closedRatio c none β n) (scalePrice (bare c β)) :=
    fun n => closed_ratio_tail c none β (hk n) hβ.le
  have h' : Envelope (fun n => pairRatio c none β (u n) (w n) (x n) (y n))
      (scalePrice (bare c β)) :=
    fun n => pair_ratio_tail c none β (hk n) hβ.le _ _ _ _
  have h₀ := sum_limit (closed_vanish hl hlam hγ hg hg' hβ.le hb ht ht') h he
  have h₁ := sum_limit (g:=fun j => F * shape K j)
    (pair_vanish hl hlam hγ hg hg' hβ.le hb ht ht' u w x y) h' hp
  rw [(shape_sum hK).tsum_eq] at h₀
  rw [((shape_sum hK).mul_left F).tsum_eq] at h₁
  have h₂ := theta_pos hK
  have h₃ := h₁.div h₀ (by positivity)
  rw [mul_div_cancel_right₀ _ (by positivity)] at h₃
  exact h₃.congr fun n => (pair_quotient c none β (hk n) hβ.le _ _ _ _).symm

end PairLimit
end Plaquette
