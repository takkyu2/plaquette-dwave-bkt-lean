module

public import Plaquette.SeedFirst
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Test only the range of the remaining Gaussian attenuation, without translation or rotation assumptions on the first moment. -/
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

variable {i l : Bool} {u v : Bond n} {m₀ : ℤ}


variable {V : Finset ℤ} {f₀ : ℤ → ℝ} {κ : Bond n × ℤ ↪ α}

theorem Leading.change (g : Leading L E W c e κ V f₀) (hs : 6 < side n) (s : ℝ) (k : ℕ) :
    changeT 0 k (first s L E W c e) =
      (slopeSum s (edgeRate k (backwards n)) V f₀ + slopeSum s (edgeRate k (onwards n)) V f₀) *
        Test.factor k (0:Site n) false := by
  rw [changeT,g.tensor_first hs,Complex.ofReal_re]

theorem Leading.left (g : Leading L E W c e κ V f₀) (hs : 6 < side n) (ha : Big a)
    (p : ∀ y ∈ Set.Icc (1/2:ℝ) 1, phase a ≤ slopeSum s y V f₀) (k : ℕ) :
    2*phase a ≤ changeT 0 k (first s L E W c e) := by
  rw [g.change hs,two_mul]
  have hp : 0 ≤ phase a := (zpow_pos ha.pos _).le
  have hf := factor_one k (0:Site n) false
  have hx := p _ (edge_rate k (backwards n))
  have hy := p _ (edge_rate k (onwards n))
  exact (add_le_add hx hy).trans (le_mul_of_one_le_right (by linarith only [hp,hx,hy]) hf)

theorem Leading.right (g : Leading L E W c e κ V f₀) (hs : 6 < side n) (ha : Big a)
    (p : ∀ y ∈ Set.Icc (1/2:ℝ) 1, slopeSum s y V f₀ ≤ -phase a) (k : ℕ) :
    changeT 0 k (first s L E W c e) ≤ -(2*phase a) := by
  rw [g.change hs,two_mul,neg_add]
  have hp : 0 ≤ phase a := (zpow_pos ha.pos _).le
  have hf := factor_one k (0:Site n) false
  have hx := p _ (edge_rate k (backwards n))
  have hy := p _ (edge_rate k (onwards n))
  refine le_trans ?_ (add_le_add hx hy)
  exact (mul_le_mul_of_nonpos_left hf (by linarith only [hp,hx,hy])).trans_eq (mul_one _)

end Seed
end Plaquette
