module

public import Plaquette.StemGlobal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Convergence of the physical stiffness from pressure derivatives at each fixed path length. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Stem
open Filter Topology Harmonic Seed.Coat Coarse.Choices Polymer Veil Arbor
open scoped Classical
variable {n d D L i : ℕ} {a b r t : ℝ} {x y : Site n} {e f : Bond n}
  {F H : Errors n} {A B S T : Part n} {u v j : Current n}

open SpinWave PairLimit

def Measured (S : ℕ → ℕ → ℝ) (F : ℕ → ℝ) (β c t : ℝ) (n : ℕ) (K : ℝ) :=
  c ≤ K ∧ K ≤ 4000*c ∧ Samples n K (S n) ∧ |β*F n - variance K| ≤ 5*t*variance K

def Limit (F : ℕ → ℝ) := ∃ x, Tendsto F atTop (𝓝 x)

theorem limit {c β : ℝ} {S : ℕ → ℕ → ℝ} {F₀ : ℕ → ℝ}
    (hc : 0 < c) (hβ : 0 < β)
    (hs : ∀ D, Limit (fun n => S n D))
    (h : ∀ t, 0 < t → t ≤ 1/100000 → ∀ᶠ n in atTop, ∃ K, Measured S F₀ β c t n K) :
    Limit F₀ := by
  obtain ⟨ε,κ,hε,hh⟩ := SpinWave.select h
  obtain ⟨K,hk,_,ht⟩ := identify (S:=S) hc hs (κ:=κ)
    (hh.mono fun _ hn => ⟨hn.1,hn.2.1,hn.2.2.1⟩)
  have hv := response_limit (hc.trans_le hk) ht
  have he : Tendsto (fun n => β*F₀ n - variance (κ n)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    have hz : Tendsto (fun n => 5*ε n*variance (κ n)) atTop (𝓝 0) := by
      simpa using (hε.const_mul 5).mul hv
    exact squeeze_zero' (Eventually.of_forall fun n => abs_nonneg _)
      (hh.mono fun _ hn => hn.2.2.2) hz
  refine ⟨variance K/β,?_⟩
  simpa only [sub_add_cancel,zero_add,mul_div_cancel_left₀ _ hβ.ne'] using
    (he.add hv).div_const β

end Stem
end Plaquette
