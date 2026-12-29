module

public import Plaquette.LumenLog
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! A small additive error in a pair winding induces a relative error in the spin-wave factor. -/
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

theorem measured {q s : ℕ → ℝ} (hf : Fades u) (hs : Tendsto s atTop (𝓝 a))
    (h : ∀ᶠ n in atTop, |q n-s n| ≤ u n) : Tendsto q atTop (𝓝 a) := by
  have hz : Tendsto (fun n => q n-s n) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    exact squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) h hf.zero
  simpa only [sub_add_cancel,zero_add] using hz.add hs

theorem relative (hf : Fades u) (ha : 0 < a) (hs : Tendsto s atTop (𝓝 a))
    (h : ∀ᶠ n in atTop, |q n-s n| ≤ u n) (X W : (n : ℕ) → Site n) :
    Tendsto (fun n => renorm (q n) (X n) (W n) / renorm (s n) (X n) (W n))
      atTop (𝓝 1) := by
  have hz : Tendsto (fun n => -Real.log (q n)*resistance (X n) (W n) -
      -Real.log (s n)*resistance (X n) (W n)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    have hh := (hf.log.const_mul 2688000).div_const (a/2)
    rw [mul_zero,zero_div] at hh
    refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ hh
    have ht : a/2 < a := by linarith
    filter_upwards [h,hs.eventually (le_mem_nhds ht),
      (measured hf hs h).eventually (le_mem_nhds ht)] with n hn hs' hq
    exact cost_diff (by positivity : 0 < a/2) hq hs' hn _ _
  simpa only [renorm,Real.exp_sub,Real.exp_zero] using hz.rexp

theorem bead_limit (hK : 0 < K) (hk : Tendsto κ atTop (𝓝 K)) :
    Tendsto (fun n => bead (κ n)) atTop (𝓝 (bead K)) :=
  (tendsto_const_nhds.div (hk.const_mul _) (by positivity)).rexp

theorem normalization (hf : Fades u) (hK : 0 < K) (hk : Tendsto κ atTop (𝓝 K))
    (h : ∀ᶠ n in atTop, Alder.Box (Y n) V β p M 1 t (u n) (κ n) D n) :
    Tendsto (fun n => ratio (Y n) none β n) atTop (𝓝 (bead K)) ∧
    ∀ X W : (n : ℕ) → Site n,
      Tendsto (fun n => renorm (ratio (Y n) none β n) (X n) (W n) /
        Horizon.gain (κ n) (X n) (W n)) atTop (𝓝 1) := by
  have hh : ∀ᶠ n in atTop,
      |ratio (Y n) none β n - bead (κ n)| ≤ distanceError p u n := by
    filter_upwards [h,reaches (twice once)] with n hn ht
    exact distance hn (hf.nn n) ht
  have ht := bead_limit hK hk
  refine ⟨measured (mild hf p) ht hh,fun X W => ?_⟩
  simpa only [renorm_exact] using relative (mild hf p) (Real.exp_pos _) ht hh X W

end Lumen
end Plaquette
