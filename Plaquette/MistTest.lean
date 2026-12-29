module

public import Plaquette.MistSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A uniform holomorphic comparison criterion for general finite charge sums. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Mist
open scoped Classical
open Filter Topology Polymer Harmonic Coarse Coarse.Sky Coarse.Choices Coarse.Background Seed
open Height hiding flat
variable {n j k d m : ℕ} {x y : Site n} {a s r b ε t L : ℝ} {w w₀ : Winding}
  {α : Type} {E A : Finset α} {H : Contact α} {X : α → Label n} {W : α → Word n}
  {e : α → ℕ} {c u : α → ℂ} {f g : ℝ → α → ℂ} {F G : ℂ → α → ℂ} {z : ℂ}

structure Family (r a s : ℝ) (H : Contact α) (X : α → Label n)
    (E : Finset α) (W : α → Word n) (e : α → ℕ) (F : ℂ → α → ℂ) : Prop where
  smooth : Smooth r E F
  cost : ∀ z ∈ disk r, Catalogue a s H X E W (F z) e

theorem Family.start (h : Family r a s H X E W e F) (hr : 0 < r) (ha : Big a)
    (hs : a ≤ s) (hu : s ≤ 2*a)
    (hp : ∀ z ∈ disk r, Spatial 0 (feed s 0 0 H X E W (F z))) :
    Initial a s r (feed s 0 0 H X E W (F 0))
      (fun z => feed s 0 0 H X E W (F z)) :=
  ⟨hr,rfl,h.smooth.route s H X W,fun z hz =>
    (h.cost z hz).all ha hs hu (by intro i x;norm_num) _ le_rfl,hp⟩

theorem estimate [DecidableEq α] (h : Catalogue a s H X E W c e)
    (ha : Big a) (hs : a ≤ s) (hu : s ≤ 2*a)
    (hc : Sky.Bounded s a j (feed s 0 0 H X E W c)) (hw : shortBand n j w)
    (hr : x=y ∨ 13440000 ≤ R (x-y)) (hcat : Catalogue a s H X E W u e)
    (hh : SameOff (wireData x y w) X E c u) :
    (Real.exp (-wall n) ≤ ‖series s 0 0 H E W c‖ ∧
      ‖series s 0 0 H E W c‖ ≤ Real.exp (wall n)) ∧
    ‖series s (Height.field x y w) (Height.offset x y w) H E W u‖ ≤
      2*‖series s 0 0 H E W c‖ := by
  have hp := ha.pos.trans_le hs
  have hv := h.value hp 0 0 c
  have hg := hcat.all ha hs hu (shortBand.field_bound hw hr) (Height.offset x y w)
    (show radius a/2 ≤ radius a by linarith [ha.radius_pos])
  have he := hc.2 x y w _ hw hg (h.matching hh s)
  have ht := hc.1
  rw [hv,h.value hp] at he
  rw [hv] at ht
  refine ⟨ht,?_⟩
  have hn := lt_of_lt_of_le (Real.exp_pos _) ht.1
  unfold series
  rw [← div_le_iff₀ hn,← norm_div]
  have ht := norm_sub_norm_le _ (1:ℂ) |>.trans he
  rw [norm_one] at ht
  linarith

end Mist
end Plaquette
