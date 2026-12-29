module

public import Plaquette.SkyRound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Freeze the real trajectory and absorb the analytic change of its marginal into the remainder. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Coarse.Sky
open scoped Classical
open Polymer Test
open Height hiding flat

variable {n j k d m : ℕ} {X Y : Label n} {o x y : Site n}
    {P Q : Packet n} {F G : Batch n} {i l : Bool} {t u : ℝ}
    {a s h b r M N ρ E R T U V : ℝ} {z : ℂ} {v : State n} {D₀ : Background n}

variable {S W : Set ℂ} {P₀ Q₀ : ℂ → Packet n} {c : ℂ → ℂ}
    {p : ℂ → Batch n} {f₀ : ℂ → ℂ}

def freeze (j k : ℕ) (F : Batch n) (t : ℝ) (u : ℂ) :=
  remainder j k F t + stripe k (delta j k F - u)

theorem stripe_add (k : ℕ) (z w : ℂ) :
    (stripe k z : Batch n) + stripe k w = stripe k (z+w) := by
  funext X
  by_cases hx : ∃ o, X = {o}
  · obtain ⟨o,rfl⟩ := hx
    simp [stripe,mode,add_smul]
  simp [stripe,single_nil _ hx]

theorem frozen (ht : Round j k F) (t u : ℝ) :
    (basic j k F t).next j k = family k (freeze j k F t u) (↑(u+t)) := by
  rw [basic_next,ht.direction,family,freeze,add_assoc,stripe_add,Complex.ofReal_add,
    ← add_assoc (delta j k F - ↑u),sub_add_cancel]
  rfl

theorem frozen_zero (g : Isotropic j k F) (t : ℝ) :
    freeze j k F t ↑(changeT j k F) = remainder j k F t := by
  rw [freeze,at_zero g,sub_self]
  funext X
  simp [stripe,mode,singleSite]

theorem Route.delta (hp : Route S j p) (k : ℕ) :
    DifferentiableOn ℂ (fun x => Sky.delta j k (p x)) S :=
  (hp.tensor k 0 false false).mul (differentiableOn_const _)

theorem Route.freeze (hp : Route S j p) (hn : ∀ x ∈ S, Solvent j k (p x) t) (w : ℂ) :
    Route S k (fun x => Sky.freeze j k (p x) t w) :=
  fun X hx => ((hp.remainder t hn) _ hx).add
    (jet_stripe ((hp.delta k).sub (differentiableOn_const w)) k X)

abbrev disk (R : ℝ) := Metric.ball (0:ℂ) R

theorem shrink {l : ℝ} (hr : 0 < R) (hl : l ≤ 1) : disk (R*l) ⊆ disk R :=
  Metric.ball_subset_ball (mul_le_of_le_one_right hr.le hl)

theorem swing {l : ℝ} (hc : DifferentiableOn ℂ c (disk R))
    (hb : ∀ x ∈ disk R, ‖c x‖ ≤ M) (hr : 0 < R) (hl : l ≤ 1)
    (hz : z ∈ disk (R*l)) : ‖c z-c 0‖ ≤ 2*M*l := by
  have h₀ := hb 0 (Metric.mem_ball_self hr)
  have hd : Set.MapsTo c (disk R) (Metric.closedBall (c 0) (2*M)) := by
    intro x hx
    rw [Metric.mem_closedBall,dist_eq_norm_sub,two_mul]
    exact (norm_sub_le ..).trans (add_le_add (hb _ hx) h₀)
  rw [← dist_eq_norm_sub]
  refine (Complex.dist_le_div_mul_dist_of_mapsTo_ball hc hd (shrink hr hl hz)).trans ?_
  have he := (norm_nonneg _).trans h₀
  exact (mul_le_mul_of_nonneg_left (Metric.mem_ball.mp hz).le
    (show 0 ≤ 2*M/R by positivity)).trans_eq (by field_simp)

end Coarse.Sky
end Plaquette
