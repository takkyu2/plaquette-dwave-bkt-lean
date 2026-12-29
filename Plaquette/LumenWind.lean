module

public import Plaquette.LumenRelative
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Continuity of displaced Gaussian weights uniformly in the source locations. -/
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

theorem summand (hK : 0 < K) (hk : Tendsto κ atTop (𝓝 K)) (X W : (n : ℕ) → Site n)
    (w : Winding) :
    Tendsto (fun n => wind (κ n) (X n) (W n) w - wind K (X n) (W n) w) atTop (𝓝 0) := by
  let S (n : ℕ) := ∑ i, Height.drift (X n) (W n) w i ^ 2
  let T := ∑ i, (|(w i:ℝ)|+1)^2
  have hs (n : ℕ) : 0 ≤ S n := sum_nonneg fun _ _ => sq_nonneg _
  have ht (n : ℕ) : S n ≤ T := by
    refine sum_le_sum fun i _ => ?_
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (drift_le i (X n) (W n) w) 2
  let f (a : ℝ) := -1/(2*a)
  have hf : Tendsto (fun n => f (κ n)) atTop (𝓝 (f K)) :=
    tendsto_const_nhds.div (hk.const_mul _) (by positivity)
  have hh := (hf.sub_const (f K)).abs.const_mul T
  rw [sub_self,abs_zero,mul_zero] at hh
  have he : Tendsto (fun n => S n * (f (κ n)-f K)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    refine squeeze_zero (fun n => abs_nonneg _) (fun n => ?_) hh
    rw [Function.comp_apply,abs_mul,abs_of_nonneg (hs n)]
    exact mul_le_mul_of_nonneg_right (ht n) (abs_nonneg _)
  have hz := (he.rexp.sub_const 1).abs
  rw [Real.exp_zero,sub_self,abs_zero] at hz
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine squeeze_zero (fun n => abs_nonneg _) (fun n => ?_) hz
  have hu : wind (κ n) (X n) (W n) w =
      wind K (X n) (W n) w * Real.exp (S n * (f (κ n)-f K)) := by
    rw [wind,wind,← Real.exp_add]
    congr 1
    unfold S f
    ring
  rw [Function.comp_apply,hu,← mul_sub_one,abs_mul,abs_of_pos (wind_pos ..)]
  exact mul_le_of_le_one_left (abs_nonneg _) (wind_le hK ..)

end Lumen
end Plaquette
