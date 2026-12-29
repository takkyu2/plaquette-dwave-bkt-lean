module

public import Plaquette.AirHull
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A real bound to the power of the number of active edges propagates to a fixed disk. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Air
open Filter Topology Metric Coarse.Sky
variable {R r B A M L : ℝ} {F G : ℂ → ℂ} {f g : ℝ → ℂ} {x y z : ℂ}
    {u v : ℕ → ℂ → ℂ} {p q : ℕ → ℝ → ℂ}

variable {s a b c d : ℝ} {k : ℕ}

theorem hull_sub (hr : r < R) (s : ℝ) : hull r s ⊆ disk R :=
  fun _ h => closedBall_subset_ball hr h.1

theorem bound_side (hr : r < R) (hs : |s| = 1) (hc : 0 ≤ c)
    (ha : 0 < a) (hb : 0 ≤ b) (hd : 0 ≤ d) (hh : b ≤ a * Real.exp (c*r^2))
    (hf : Ext R f F) (hu : Bound R (b^k*d) F)
    (ht : ∀ t, |t| < R → ‖f t‖ ≤ a^k*d)
    (hz : z ∈ hull r s) :
    ‖F z‖ ≤ (a * ‖barrier r s c z‖)^k * d := by
  let H := fun z => F z / (barrier r s c z)^k
  have hne (z : ℂ) : barrier r s c z ^ k ≠ 0 := pow_ne_zero _ (Complex.exp_ne_zero _)
  have he (z : ℂ) : ‖H z‖ ≤ a^k*d ↔ ‖F z‖ ≤ (a * ‖barrier r s c z‖)^k * d := by
    unfold H
    rw [norm_div,
      div_le_iff₀ (norm_pos_iff.mpr (hne z)),norm_pow,mul_pow,mul_right_comm]
  have hh' : DifferentiableOn ℂ H (disk R) :=
    hf.1.div ((barrier_holo r s c).differentiableOn.pow _) (fun y _ => hne y)
  have ht' : DiffContOnCl ℂ H (hull r s) :=
    ⟨hh'.mono (hull_sub hr s),by rw [(hull_closed ..).closure_eq];exact (hh'.mono (hull_sub hr s)).continuousOn⟩
  apply (he z).mp
  refine Complex.norm_le_of_forall_mem_frontier_norm_le
    (isBounded_closedBall.subset (show hull r s ⊆ _ from Set.inter_subset_left)) ht' (fun y hy => ?_) (subset_closure hz)
  rw [he]
  obtain ⟨hm,h⟩ := edge hy hs
  have hm' := hull_sub hr s hm
  rcases h with h | h
  · have hi : (y.re:ℂ) = y := Complex.ext rfl (by simp [h])
    have hj : |y.re| < R := by
      rw [← hi] at hm'
      simpa [disk,Metric.mem_ball] using hm'
    have hv := ht _ hj
    rw [← hf.2 _ hj,hi] at hv
    exact hv.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha.le
      (le_mul_of_one_le_right ha.le (barrier_diam hc h)) _) hd)
  exact (hu _ hm').trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb
    (hh.trans (mul_le_mul_of_nonneg_left (barrier_arc hc hs h hm.2) ha.le)) _) hd)

end Air
end Plaquette
