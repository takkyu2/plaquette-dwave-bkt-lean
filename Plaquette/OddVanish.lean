module

public import Plaquette.OddRatio
public import Plaquette.Twice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The thermodynamic limit of every unwanted joint coefficient is zero, including for arbitrary moving sources. -/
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

open Flux Harmonic Filter Topology

theorem disappears (ht : 0 < τ) (ht' : τ < 1) {f : ℕ → ℝ} {A : ℝ}
    (h : ∀ n, |f n| ≤ A*τ^side n) : Tendsto f atTop (𝓝 0) := by
  have hs := (tendsto_pow_atTop_nhds_zero_of_lt_one ht.le ht').comp
    (show Tendsto side atTop atTop from tendsto_atTop_mono
      (f:=fun n : ℕ => n) (fun _ => by unfold side; omega) tendsto_id)
  have hu := hs.const_mul A
  rw [mul_zero] at hu
  exact squeeze_zero_norm (fun n => (Real.norm_eq_abs _).le.trans (h n)) hu

theorem closed_vanish (hl : Local.Matches l U d)
    (hlam : |lam| ≤ 11/10) (hγ : |γ| ≤ 201/500)
    (hg : 0 ≤ g) (hg' : g ≤ threshold r m q b τ)
    (hβ : 0 ≤ β) (hb : β*g^2 ≤ b) (ht : 0 < τ) (ht' : τ < 1)
    (j : Winding) (hj : j ∉ Set.range twice) :
    let c := model r m q U d g lam (Local.potential l U d g γ)
    Tendsto (fun n => closedRatio c none β n j) atTop (𝓝 0) := by
  intro c
  obtain ⟨a,ha⟩ := not_twice hj
  exact disappears ht ht' (fun n => (both_odd hl hlam hγ hg hg' hβ hb ht ht'.le n a j ha).1)

theorem pair_vanish (hl : Local.Matches l U d)
    (hlam : |lam| ≤ 11/10) (hγ : |γ| ≤ 201/500)
    (hg : 0 ≤ g) (hg' : g ≤ threshold r m q b τ)
    (hβ : 0 ≤ β) (hb : β*g^2 ≤ b) (ht : 0 < τ) (ht' : τ < 1)
    (u w : ℕ → Fin 4 → Square.Orb r m) (x y : ∀ n, Site n)
    (j : Winding) (hj : j ∉ Set.range twice) :
    let c := model r m q U d g lam (Local.potential l U d g γ)
    Tendsto (fun n => pairRatio c none β (u n) (w n) (x n) (y n) j) atTop (𝓝 0) := by
  intro c
  obtain ⟨a,ha⟩ := not_twice hj
  exact disappears ht ht' (fun n => (both_odd hl hlam hγ hg hg' hβ hb ht ht'.le n a j ha).2
    (u n) (w n) (x n) (y n))

end Odd
end Plaquette
