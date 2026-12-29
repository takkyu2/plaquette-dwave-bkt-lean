module

public import Plaquette.RaisePrice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Root a connected selection at the observed tile and sum arbitrarily many compatible harmonics. -/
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


def tiny : ℝ := 1/10^10

theorem Layout.sweep (g : Layout H L E W) (hr : 1 ≤ r) (hz : 1 ≤ z)
    (hf : ∀ i ∈ E, 0 ≤ f i) (hb : LocalSum 0 E L (raisePrice L r z e f) tiny)
    (hc : C ⊆ bunch L E) (ht : ∀ A ∈ C, t ≤ ∑ i ∈ A, e i) :
    LocalSum 0 C (region L) (paidRate 0 r (region L) (flat f)) ((r * z^t)⁻¹) := by
  have hp := zero_lt_one.trans_le hr
  have hn := zero_lt_one.trans_le hz
  refine ⟨by positivity,fun A ha => mul_nonneg (charge_pos hr ..).le
    (prod_nonneg fun _ hi => hf _ ((mem_zones.mp (hc ha)).1 hi)),fun o => ?_⟩
  rw [← one_div,le_div_iff₀ (by positivity),mul_comm]
  have hm (i : α) (hi : i ∈ E) :
      4 * ∑ l ∈ hood (graph (reach 0) L) E i, raisePrice L r z e f l ≤ tiles 0 (L i) := by
    have h₁ : spanR 0 ≤ side n := by simp [spanR,side]
    have h₂ : (reach 0:ℝ)+lengthR 0 ≤ 2001*lengthR 0 := by norm_num [reach,lengthR,spanR]
    have hx := (mem_labels.mp (g.allowed i hi)).1
    have h₃ := hb.hood h₁ h₂ i hx
    unfold tiny at h₃
    linarith only [h₃,Nat.cast_nonneg (α:=ℝ) (tiles 0 (L i))]
  refine le_trans ((flat_law (graph (reach 0) L) hb.nonneg).region hb.nonneg hm
    (show around E L (spanR 0) o ⊆ E from filter_subset ..) ?_ ?_) ?_
  · intro A ha
    exact zone_root (fun _ _ => Subset.refl _) (filter_subset_filter _ hc ha)
  · intro A ha
    have hh := (mem_around.mp ha).1
    exact boosted hr hz (fun _ hi => hf _ ((mem_zones.mp (hc hh)).1 hi)) (ht _ hh)
      (mem_labels.mp (g.group (hc hh))).1
  have hw := hb.bound o
  unfold tiny at hw
  linarith only [hw]

end Seed
end Plaquette
