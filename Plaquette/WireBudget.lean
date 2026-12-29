module

public import Plaquette.BaseBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The same scale and test parameters absorb every two-point comparison, uniformly in the strength of the local sources. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Coarse
open scoped Classical
open Polymer Test
open Height hiding flat

variable {n j k d : ℕ} {X Y : Label n} {o x y : Site n} {P Q : Packet n}
    {F : Batch n} {i l : Bool} {t : ℝ}

open Scale
variable {s h b r ρ T U l₀ u₀ : ℝ} {v : State n} {a i₀ m : ℕ}
    {q : ℝ → ℝ} {S : Set ℝ}
variable {E V W C δ : ℝ} {D : Background n} {G : Batch n} {J : ℕ → ℕ}
    {p : ℝ → State n} {x₀ : ℝ}
variable {M B A C₀ : ℝ} {P₀ : ℝ → Batch n}


namespace Choices
open Harmonic Background
variable {a₀ f g : ℝ} {p₁ p₂ : ℤ}

namespace Stretch
variable (g₀ : Stretch a₀ b)
include g₀

theorem debit (hs : a₀ ≤ s) (hz : Cap a₀ D.lossZone 1)
    (hE : Cap a₀ E (-1980)) (hV : Cap a₀ V (-1740)) :
    Debit D s (radius a₀) b (weight a₀) E V (other a₀/2) (shift a₀) := by
  have ha := g₀.big
  have h₂ := ha.const (f:=2) (by norm_num) (by norm_num)
  have h₈ := ha.const (f:=8) (by norm_num) (by norm_num)
  have hg := hE.add hV
  have hb := h₂.mul (ha.paid.mul hg)
  have hl := ((ha.inverse.mul (g₀.growth.mul hV)).add
    ((g₀.biased hs).mul (hz.mul hV))).add (ha.force.mul (g₀.growth.mul hE))
  have he := hl.add (g₀.quadratic.mul (hb.pow 2))
  exact ⟨hE.pos,hV.pos,g₀.enough_of (hb.raise (by decide)),
    he.half (by decide),((h₈.mul hz).mul hg).le (by decide)⟩

theorem start_debit (hs : a₀ ≤ s) (hz : Cap a₀ D.lossZone 1) :
    Debit D s (radius a₀) b (weight a₀) (initial a₀) (initial a₀) (other a₀) (shift a₀) := by
  have hi := g₀.big.power (-1980)
  have h₁ := g₀.debit hs hz hi (hi.raise (by decide))
  have ht : 0 ≤ other a₀ := (zpow_pos g₀.big.pos _).le
  exact {h₁ with expense := h₁.expense.trans (half_le_self ht)}

theorem rule_debit (hs : a₀ ≤ s) (hz : Cap a₀ D.lossZone 1) :
    Debit D s (radius a₀) b (weight a₀) (unitFee a₀) (other a₀) (other a₀/2) (shift a₀) :=
  g₀.debit hs hz (g₀.big.unit.raise (by decide)) (g₀.big.power _)
end Stretch

theorem Big.shift_small (ha : Big a₀) : shift a₀+2*shift a₀ ≤ 1/50 := by
  rw [shift,zpow_neg_one]; have := ha.pos;field_simp;linarith [ha.base]

end Choices

end Coarse
end Plaquette
