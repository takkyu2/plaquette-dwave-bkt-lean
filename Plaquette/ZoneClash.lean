module

public import Plaquette.CoarseZone
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Geometric conditions for merging old and relocated labels. A one-scale gap suffices even when two roots move. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Coarse
open scoped Classical
open Polymer Height Test

variable {n j k d a : ℕ} {X Y Z₀ : Label n} {s h M N W b : ℝ}
    {P Q : Packet n} {o : Site n}
variable {α : Type} {G H J : Contact α} {A B C D E U V : Finset α} {x y : α}
    {X₀ Y₀ : α → Label n} {p u : α → Packet n} {w : α → ℂ} {m v : α → ℝ}


theorem band_edge (h : X.Nonempty) :
    (band n d).hit X Y ↔ ∃ x ∈ X, ∃ y ∈ Y, R (x-y) ≤ d := by
  rw [band_iff h,Far]
  push Not
  rfl

theorem region_contact (ha : A.Nonempty) (h : ∀ x ∈ A, (X₀ x).Nonempty) :
    (groups (graph d X₀)).hit A B ↔ (band n d).hit (region X₀ A) (region X₀ B) := by
  rw [band_iff (region_some ha h)]
  have hh (hf : Far d (region X₀ A) (region X₀ B)) : Apart (graph d X₀) A B := by
    intro x hx y hy
    exact fun e => ((band_iff (h x hx)).mp e)
      (far_sub hf (into_region X₀ hx) (into_region X₀ hy))
  refine ⟨fun e hf => ?_,fun he => Or.inr fun p => he (apart_region p)⟩
  rcases e with rfl|hn
  · obtain ⟨x,hx⟩ := ha
    exact hh hf x hx x hx ((graph d X₀).self _)
  exact hn (hh hf)

def reach (j : ℕ) := 2000*spanR j

theorem reach_apart (j : ℕ) : apart j ≤ reach j :=
  Nat.mul_le_mul_right _ (by norm_num)

theorem reach_step (g : Zoom n j k b) : reach j ≤ apart k := by
  have := g.stepN
  unfold reach apart
  omega

structure Move (j : ℕ) (X Y : Label n) : Prop where
  live : Y.Nonempty
  sub : Y ⊆ X
  cover : ∀ x ∈ X, Near Y (spanR j) x

theorem Move.self (j : ℕ) (h : X.Nonempty) : Move j X X :=
  ⟨h,Subset.refl _,fun x hx => ⟨x,hx,by simp [R_zero]⟩⟩

theorem Move.root (h : SmallAt j X o) : Move j X {o} :=
  ⟨singleton_nonempty _,singleton_subset_iff.mpr h.root,
    fun x hx => ⟨o,mem_singleton_self _,h.localFit x hx⟩⟩

theorem Move.clash {U V : Label n} (hu : Move j X U) (hv : Move j Y V)
    (hj : j ≤ k) (he : (band n (apart k)).hit X Y) :
    (band n (reach k)).hit U V := by
  obtain ⟨x,hx,y,hy,hxy⟩ := (band_edge (hu.live.mono hu.sub)).mp he
  refine Or.inr fun hf => (not_lt.mpr hxy) ?_
  exact hf.separate (by unfold reach apart; have := span_mono hj; omega) (hu.cover x hx) (hv.cover y hy)

end Coarse
end Plaquette
