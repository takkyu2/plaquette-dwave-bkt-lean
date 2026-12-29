module

public import Plaquette.MultiPay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Bound the initial contribution of each compatible selection by a product, including nonneutral Poisson frequencies. -/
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

def price (s : ℝ) (W : α → Word n) (c : α → ℂ) (i : α) := ‖c i‖ * fee s (W i)

theorem price_nonneg (s : ℝ) (W : α → Word n) (c : α → ℂ) (i : α) :
    0 ≤ price s W c i := mul_nonneg (norm_nonneg _) (Real.exp_pos _).le

theorem Layout.good (g : Layout H L E W) (a : Exclusive H E W)
    (hI : fieldCap I) (hs : 1 ≤ s) (hh : h*s ≤ 1/500) (φ : Face n) (c : α → ℂ) (ha : A ⊆ E) :
    Good s h 0 (region L A) (block s I φ H W c A) (flat (price s W c) A) := by
  refine (((g.localSum ha).good hI hs hh φ).scale _).mono ?_
  rw [term]
  split
  · rename_i he
    simp only [flat,price,prod_mul_distrib,norm_prod]
    exact mul_le_mul_of_nonneg_left (a.bound ha he _) (prod_nonneg fun _ _ => norm_nonneg _)
  rw [norm_zero,zero_mul]
  exact prod_nonneg fun _ _ => price_nonneg ..

theorem Layout.pressed (g : Layout H L E W) (a : Exclusive H E W)
    (hI : fieldCap I) (hs : 1 ≤ s) (hh : h*s ≤ 1/500)
    (hr : 1 ≤ r) (φ : Face n) (C : Finset (Finset α))
    (hc : C ⊆ bunch L E)
    (hm : LocalSum 0 C (region L) (paidRate 0 r (region L) (flat (price s W c))) p) :
    Sized s h 0 r (press (region L) (block s I φ H W c) C) p :=
  press_cost hr (fun _ ha => g.good a hI hs hh _ _ (mem_zones.mp (hc ha)).1)
    (fun _ _ => Subset.refl _) (fun _ ha => g.group (hc ha)) hm

end Seed
end Plaquette
