module

public import Plaquette.SeedRank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Simultaneous local estimates for all activities and for the remainder after the first variation. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Seed
open scoped Classical
open Matrix Finset Test Polymer Coarse
open Height hiding flat
variable {n j k : ℕ} {X Y : Label n} {o x y : Site n} {s h b p q r : ℝ}
    {I J : Flow n} {ψ φ : Face n} {m : Site n → ℤ}

variable {α : Type} {A B E : Finset α} {H : Contact α}
    {L : α → Label n} {W : α → Word n} {c u : α → ℂ} {D : Coarse.Background n}
    {d : α → ℝ}
variable {z : ℝ} {e : α → ℕ} {C : Finset (Finset α)} {f : α → ℝ} {t : ℕ}

open Coarse.Choices Coarse.Background
variable {a : ℝ}

def boost (a : ℝ) := a^(1720:ℤ)

structure Catalogue (a s : ℝ) (H : Contact α) (L : α → Label n) (E : Finset α)
    (W : α → Word n) (c : α → ℂ) (e : α → ℕ)  : Prop extends Layout H L E W where
  distinct : Exclusive H E W
  degrees : ∀ i ∈ E, 1 ≤ e i
  budget : LocalSum 0 E L (raisePrice L (Choices.weight a) (boost a) e (price s W c)) tiny


namespace Catalogue
variable (w : Catalogue a s H L E W c e) (ha : Big a) (hs : a ≤ s) (hu : s ≤ 2*a)
include w ha hs hu

theorem grouped (hI : fieldCap I) (φ : Face n) (hh : h ≤ radius a) (hc : C ⊆ bunch L E)
    (ht : ∀ A ∈ C, t ≤ ∑ i ∈ A, e i) :
    Sized s h 0 (Choices.weight a) (press (region L) (block s I φ H W c) C)
      ((Choices.weight a * boost a^t)⁻¹) := by
  have hr : 1 ≤ Choices.weight a := by linarith [ha.weight_large]
  have hz : 1 ≤ boost a := one_le_zpow₀ ha.one (by decide)
  have he : h*s ≤ 1/500 := (mul_le_mul_of_nonneg_right hh
    (ha.pos.trans_le hs).le).trans (by rw [mul_comm]; exact ha.width_high hu)
  exact w.pressed w.distinct hI (ha.one.trans hs) he hr φ _ hc (w.sweep hr hz
    (fun _ _ => price_nonneg ..) w.budget hc ht)

theorem all (hI : fieldCap I) (φ : Face n) (hh : h ≤ radius a) :
    Sized s h 0 (Choices.weight a) (feed s I φ H L E W c) (initial a) := by
  have hw := w.grouped ha hs hu hI φ hh (Subset.refl _) (fun _ h₁ => (rank_lower w.degrees h₁).1)
  rw [pow_one,Choices.weight,boost,← zpow_add₀ ha.pos.ne',← _root_.zpow_neg] at hw
  exact hw

theorem tail :
    Sized s (radius a) 0 (Choices.weight a) (second s H L E W c e) (a^(-3700:ℤ)) := by
  have hI : fieldCap (0 : Flow n) := by intro i x; norm_num
  have hw := w.grouped ha hs hu hI 0 le_rfl (show rest L E e ⊆ bunch L E from filter_subset ..)
    (t:=2) (fun _ h₁ => (mem_filter.mp h₁).2)
  rw [pow_two,Choices.weight,boost,← zpow_add₀ ha.pos.ne',← zpow_add₀ ha.pos.ne',← _root_.zpow_neg] at hw
  exact hw

end Catalogue

end Seed
end Plaquette
