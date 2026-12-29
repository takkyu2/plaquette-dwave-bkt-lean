module

public import Plaquette.MistTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Every real pair in a common holomorphic family admits a simultaneous extension. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Mist
open scoped Classical
open Test Filter Topology Polymer Harmonic Coarse Coarse.Sky Coarse.Choices Coarse.Background Seed
open Height hiding flat
variable {n j k d m : ℕ} {x y : Site n} {a s r b ε t L : ℝ} {w w₀ : Winding}
  {α : Type} {E A : Finset α} {H : Contact α} {X : α → Label n} {W : α → Word n}
  {e : α → ℕ} {c u : α → ℂ} {f g : ℝ → α → ℂ} {F G : ℂ → α → ℂ} {z : ℂ}

def limitCost (n : ℕ) := Real.exp (2*wall n)

theorem over {L M : ℝ} (hl : L ≤ Real.exp (wall n)) (hm : Real.exp (-wall n) ≤ M) :
    L ≤ limitCost n * M := by
  refine hl.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hm (Real.exp_pos _).le))
  rw [limitCost,← Real.exp_add,show 2*wall n + -wall n=wall n by ring]

theorem lift [DecidableEq α] (ha : Stretch a (lengthR d))
    (hb : Calibrated n d m w₀ (Choices.tiny a) (other a) ε) (he : ε ≤ 1/100)
    {T : ℝ → ℝ} {U : ℝ → α → ℂ} {l v : ℝ}
    (h : Tour a d l v T H X E W U e) :
    ∃ t ∈ Set.Icc l v, ∀ {r : ℝ} {F G : ℂ → α → ℂ}, 0 < r → F 0 = U t →
      Family r a (T t) H X E W e F → Family r a (T t) H X E W e G →
      (∀ z ∈ disk r, Spatial 0 (feed (T t) 0 0 H X E W (F z))) →
      shortBand n (levels d m) w → (x=y ∨ 13440000 ≤ R (x-y)) →
      (∀ z ∈ disk r, SameOff (wireData x y w) X E (F z) (G z)) →
      Air.Pair (window n a r) (limitCost n) 2
        (fun q => series (T t) 0 0 H E W (F q))
        (fun q => series (T t) (Height.field x y w) (Height.offset x y w) H E W (G q)) := by
  have hz := (wide_schedule ha.large hb.2.1).1
  rw [show levels d 0 = d by simp [levels]] at hz
  obtain ⟨t,ht,hc⟩ := Sky.solve ha (h.start ha hz) hb he
  refine ⟨t,ht,?_⟩
  intro r F G hr h₀ hf hg hs hw hxy hh
  obtain ⟨h₁,h₂⟩ := h.band _ ht
  have hst := hf.start hr ha.big h₁ h₂ hs
  rw [h₀] at hst
  have hl := window_safe ha hb.2.1 hr
  have hm : disk (window n a r) ⊆ disk r :=
    Set.Subset.trans (Metric.ball_subset_ball hl) (safe_sub ha.big hr m)
  have eh (z : ℂ) (hz : z ∈ disk (window n a r)) :=
    estimate (hf.cost _ (hm hz)) ha.big h₁ h₂ (hc _ _ hst z (Metric.ball_subset_ball hl hz))
      hw hxy (hg.cost _ (hm hz)) (hh _ (hm hz))
  have h₀ := (eh 0 (Metric.mem_ball_self (window_pos ha.big hr n))).1
  refine ⟨_,_,⟨(hf.smooth.series _ _ _ _ _).mono hm,fun _ _ => rfl⟩,
    ⟨(hg.smooth.series _ _ _ _ _).mono hm,fun _ _ => rfl⟩,?_⟩
  intro z hz
  obtain ⟨⟨hn,hu⟩,hh⟩ := eh z hz
  exact ⟨over h₀.2 hn,over hu h₀.1,hh⟩

end Mist
end Plaquette
