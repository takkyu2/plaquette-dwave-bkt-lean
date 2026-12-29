module

public import Plaquette.Debit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Propagation with a single logarithmic error per comparison scale. -/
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

variable (a₀ : Debit D s h b r E V W C) (c : Setup n s h j k b r ρ)
    (hd : 1 ≤ D.radius) (hl : D.CanLift s h j)

include c a₀ hd hl

theorem Debit.step {M : ℝ} (g : v.Live s h j r M) (he : globalFee M v.t ≤ E)
    (u : Sized s (h/2) j r G V) (m : D.Matches s j (v.raw j) G) :
    ∃ (P₀ : Batch n) (l : ℂ), ‖l‖ ≤ C ∧
    read j G = Complex.exp l * v.takeOut j k * read k P₀ ∧
    Sized s (h/2) k r P₀ W ∧ D.Matches s k ((v.advance j k).raw k) P₀ := by
  have hb : 0 ≤ globalFee M v.t := by
    obtain ⟨q,hq⟩ := g.good
    exact add_nonneg hq.pay.base (mul_nonneg multiplierCost_pos.le (abs_nonneg _))
  have aa := a₀.lower c hb he
  obtain ⟨_,h₁,h₂⟩ := c.biased g hl u aa.affordable m
  obtain ⟨l,hl₁,hl₂⟩ := c.cash_log g u aa.affordable D
  exact ⟨_,l,hl₂.trans aa.log,by rw [h₁,hl₁],h₂.mono aa.expense,c.lifted g hl m hd⟩

omit a₀ hd hl c in
theorem debit_band (u : Debit D s h b r (U+multiplierCost*T) V (V/2) C)
    (c : Setup n s h j k b r ρ) (d : ℕ) :
    Debit D s h b r (width (U+multiplierCost*T) d) (width V d) (width V (d+1)) (width C d) := by
  rw [width_succ,show width V d/2 = width (V/2) d by unfold width;ring]
  exact u.shrink c (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))

omit a₀ hd hl c in
theorem fee_in_band (ht : |t| ≤ width T a) (U : ℝ) :
    globalFee (width U a) t ≤ width (U+multiplierCost*T) a := by
  exact (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left ht multiplierCost_pos.le)).trans
    (by unfold width; exact le_of_eq (by ring))

end Coarse
end Plaquette
