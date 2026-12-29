module

public import Plaquette.SlopeTail
public import Plaquette.SlopeOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! Exponential localization promotes pointwise convergence to all directional orders. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Slope
open Filter Topology PairLimit Height Harmonic Flux Horizon SpinWave
open scoped Classical
set_option synthInstance.maxSize 4096
variable {K L β a : ℝ} {n m : ℕ} {f g : Winding → ℝ}
  {P I E : Type} [Fintype P] [DecidableEq P] [Fintype I] [Fintype E]
  {G : Cell P I E} {k : Option ℕ}

variable {F : ℕ → Winding → ℝ}

theorem Tail.level (hf : Tail a f) (hF : ∀ᶠ n in atTop, Tail a (F n))
    (hl : ∀ w, Tendsto (fun n => F n w) atTop (𝓝 (f w))) (d : ℝ × ℝ) (m : ℕ) :
    Level (fun n => transform (F n) d m) (transform f d m) := by
  constructor
  · let b := ∑' w, cover d m a w
    refine ⟨|b|+1,by positivity,fun p t => ?_⟩
    apply le_trans _ ((le_abs_self b).trans (le_add_of_nonneg_right zero_le_one))
    exact integrate (fun w => by simpa only [Real.norm_eq_abs] using hf.dom d m p t w)
      (hf.sum d m p t).hasSum (cover_sum d m a).hasSum
  let u (n : ℕ) (w : Winding) := cost d m * Real.exp (size w) * |F n w - f w|
  have hu : ∀ᶠ n in atTop, ∀ w, ‖u n w‖ ≤ cover d m (a+a) w := by
    filter_upwards [hF] with n hn w
    unfold u
    have := cost_nn d m
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact (hn.diff hf).major d m w
  have hz : Tendsto (fun n => ∑' w, u n w) atTop (𝓝 0) := by
    have h (w : Winding) : Tendsto (fun n => u n w) atTop (𝓝 0) := by
      simpa [u] using (((hl w).sub_const (f w)).abs.const_mul (cost d m * Real.exp (size w)))
    simpa only [tsum_zero] using tendsto_tsum_of_dominated_convergence
      (f:=u) (g:=fun _ => (0:ℝ)) (cover_sum d m (a+a)) h hu
  intro ε he
  filter_upwards [hF,hu,hz.eventually (gt_mem_nhds he)] with n hn hh ht p t
  apply le_trans _ (le_of_lt ht)
  refine integrate (fun w => ?_) ((hn.sum d m p t).hasSum.sub (hf.sum d m p t).hasSum)
    (Summable.of_norm_bounded (cover_sum d m (a+a)) hh).hasSum
  rw [← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_right (wave_bound ..) (abs_nonneg _)

theorem Tail.smooth (hf : Tail a f) (hF : ∀ᶠ n in atTop, Tail a (F n))
    (hl : ∀ w, Tendsto (fun n => F n w) atTop (𝓝 (f w))) (d : ℝ × ℝ) (r m : ℕ) :
    Jet r (fun n => transform (F n) d m) (transform f d m) := by
  induction r generalizing m with
  | zero => exact hf.level hF hl d m
  | succ r ih =>
    exact ⟨ih m,_,_,⟨hF.mono fun _ hn => hn.step d m,hf.step d m⟩,ih (m+1)⟩

end Slope
end Plaquette
