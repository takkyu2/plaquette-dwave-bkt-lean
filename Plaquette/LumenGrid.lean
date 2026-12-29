module

public import Plaquette.LumenVacuum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! From a mixed-limit comparison to convergence for every growing separation. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Lumen
open scoped Classical
open Filter Topology Harmonic Horizon PairLimit Flux
variable {O I B Z : Type} [Fintype O] [DecidableEq O] [Fintype I] [Fintype B]
    {n D : ℕ} {K M p α t E β : ℝ} {x y : Site n} {i j : Z}
    {G : Cell O I B} {V : Z → Fin 4 → O}

open SpinWave Height Alder
set_option synthInstance.maxSize 4096

variable {u v κ Q : ℕ → ℝ} {Y : ℕ → Cell O I B} {φ : ℕ → ℕ}

variable {q s : ℕ → ℝ} {a : ℝ} {X W : (n : ℕ) → Site n}

variable {A : ArrayOf Z} {k : ℕ → Option ℕ}

theorem grid_bound {L : ℝ} {f : ℕ → ℝ}
    (h : ∀ t, 0 < t → t ≤ 1/100 →
      ∃ b : ℕ × ℕ → ℝ, Tendsto b grid (𝓝 (41*t)) ∧
        ∀ᶠ k : ℕ × ℕ in grid, |f k.2 - L| ≤ b k) :
    Tendsto f atTop (𝓝 L) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε he
  let r := min (ε/42) (1/100)
  have hr : 0 < r := by unfold r;positivity
  obtain ⟨b,hb,hh⟩ := h r hr (min_le_right ..)
  have hv : 41*r < ε := by unfold r;linarith only [he,(min_le_left (ε/42) (1/100))]
  have hi : ∀ᶠ k : ℕ × ℕ in grid, dist (f k.2) L < ε := by
    filter_upwards [hh,hb.eventually (gt_mem_nhds hv)] with k hk hl
    rw [Real.dist_eq]
    exact hk.trans_lt hl
  obtain ⟨_,hi⟩ := (eventually_curry_iff.mp hi).exists
  exact hi

theorem grid_square {L : ℝ} {f : ℕ → ℝ}
    (h : ∀ t, 0 < t → t ≤ 1/100 →
      ∃ (d w : ℕ → ℝ) (b : ℕ × ℕ → ℝ), Tendsto w atTop (𝓝 1) ∧
        Tendsto b grid (𝓝 (L^2)) ∧
        ∀ᶠ k : ℕ × ℕ in grid, f k.2 = w k.2 * d k.2 ∧ |d k.2 ^ 2 - b k| ≤ 41*t) :
    Tendsto (fun n => f n ^ 2) atTop (𝓝 (L^2)) := by
  apply grid_bound
  intro t ht ht'
  obtain ⟨d,w,b,hw,hb,hh⟩ := h t ht ht'
  have he := (hw.comp along_second).pow 2
  have hv := (he.mul_const (41*t)).add (((he.mul hb).sub_const (L^2)).abs)
  rw [one_pow,one_mul,one_mul,sub_self,abs_zero,add_zero] at hv
  refine ⟨_,hv,?_⟩
  filter_upwards [hh] with k hk
  simp only [Function.comp_apply,hk.1,mul_pow]
  refine (abs_sub_le _ (w k.2 ^ 2 * b k) _).trans (add_le_add_left ?_ _)
  rw [← mul_sub,abs_mul,abs_of_nonneg (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_left hk.2 (sq_nonneg _)

end Lumen
end Plaquette
