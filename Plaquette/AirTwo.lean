module

public import Plaquette.AirBar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A volume-independent radius from two bounds exponential in a local support size. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Air
open Filter Topology Metric Coarse.Sky
variable {R r B A M L : ℝ} {F G : ℂ → ℂ} {f g : ℝ → ℂ} {x y z : ℂ}
    {u v : ℕ → ℂ → ℂ} {p q : ℕ → ℝ → ℂ}

variable {s a b c d : ℝ} {k : ℕ}

theorem barrier_small (r s c : ℝ) : ∀ᶠ z in 𝓝 (0:ℂ), ‖barrier r s c z‖ < 2 := by
  have hu : ‖barrier r s c 0‖ < 2 := by norm_num [barrier]
  exact (barrier_holo r s c).continuous.norm.continuousAt.eventually (gt_mem_nhds hu)

theorem two (hR : 0 < R) (ha : 0 < a) (hb : 0 ≤ b) :
    ∃ r, 0 < r ∧ r < R ∧ ∀ (k : ℕ) (d : ℝ) (f : ℝ → ℂ), 0 ≤ d →
      Box R (b^k*d) f → (∀ t, |t| < R → ‖f t‖ ≤ a^k*d) → Box r ((2*a)^k*d) f := by
  let ρ := R/2
  have hρ : 0 < ρ := by unfold ρ;positivity
  have hρ' : ρ < R := by unfold ρ;linarith
  let c := b/a/ρ^2
  have hc : 0 ≤ c := by unfold c;positivity
  have hh : b ≤ a * Real.exp (c*ρ^2) := by
    unfold c
    rw [div_mul_cancel₀ _ (by positivity),mul_comm,← div_le_iff₀ ha]
    linarith only [Real.add_one_le_exp (b/a)]
  obtain ⟨δ,hδ,he⟩ := Metric.mem_nhds_iff.mp
    ((barrier_small ρ 1 c).and (barrier_small ρ (-1) c))
  refine ⟨min δ ρ,lt_min hδ hρ,(min_le_right ..).trans_lt hρ',?_⟩
  rintro k d f hd ⟨F,hf,hu⟩ ht
  have hs : min δ ρ ≤ R := (min_le_right ..).trans hρ'.le
  refine ⟨F,⟨hf.1.mono (ball_subset_ball hs),fun _ h => hf.2 _ (h.trans_le hs)⟩,?_⟩
  intro z hz
  obtain ⟨h₁,h₂⟩ := he (ball_subset_ball (min_le_left ..) hz)
  have hz' : z ∈ closedBall (0:ℂ) ρ :=
    ball_subset_closedBall (ball_subset_ball (min_le_right ..) hz)
  have hx (s : ℝ) (ht' : |s| = 1) (hi : 0 ≤ s*z.im) (hm : ‖barrier ρ s c z‖ < 2) :
      ‖F z‖ ≤ (2*a)^k*d :=
    (bound_side hρ' ht' hc ha hb hd hh hf hu ht (z:=z) ⟨hz',hi⟩).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
        (by rw [mul_comm 2];gcongr) _) hd)
  rcases le_total 0 z.im with h | h
  · exact hx 1 (by norm_num) (by simpa) h₁
  exact hx (-1) (by norm_num) (by simpa) h₂

end Air
end Plaquette
