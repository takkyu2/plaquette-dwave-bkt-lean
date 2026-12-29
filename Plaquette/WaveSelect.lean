module

public import Plaquette.WaveVar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! A single sequence of widths for both axes, all sites and all labels. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace SpinWave
open Filter Topology PairLimit Height
set_option synthInstance.maxSize 4096


def tol (j : ℕ) := (1/100000:ℝ) * (1/(j+1))

theorem tol_pos (j : ℕ) : 0 < tol j := by unfold tol;positivity

theorem tol_small (j : ℕ) : tol j ≤ 1/100000 := by
  unfold tol
  field_simp
  linarith

theorem tol_zero : Tendsto tol atTop (𝓝 0) := by
  unfold tol
  simpa only [mul_zero] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).const_mul
    (1/100000:ℝ)

theorem select {Q : ℝ → ℕ → ℝ → Prop}
    (h : ∀ t, 0 < t → t ≤ 1/100000 → ∀ᶠ n in atTop, ∃ K, Q t n K) :
    ∃ ε K : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ n in atTop, Q (ε n) n (K n) := by
  classical
  let p (n j : ℕ) := ∃ K, Q (tol j) n K
  have hp (j : ℕ) : ∀ᶠ n in atTop, p n j := h _ (tol_pos j) (tol_small j)
  let u (n : ℕ) := Nat.findGreatest (p n) n
  have hu : Tendsto u atTop atTop := by
    apply tendsto_atTop.mpr
    intro j
    filter_upwards [eventually_ge_atTop j,hp j] with n hn hh
    exact Nat.le_findGreatest hn hh
  let K (n : ℕ) := if he : p n (u n) then he.choose else 0
  refine ⟨tol ∘ u,K,tol_zero.comp hu,?_⟩
  filter_upwards [hp 0] with n hn
  have he : p n (u n) := Nat.findGreatest_spec (Nat.zero_le _) hn
  unfold K
  rw [dite_eq_left he]
  exact he.choose_spec

end SpinWave
end Plaquette
