module

public import Plaquette.TiltLog
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Requirements for one comparison step, including the initial non-contracting step. -/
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

structure Debit (D : Background n) (s h b r E V W C : ℝ) : Prop where
  epos : 0 ≤ E
  vpos : 0 ≤ V
  affordable : enough b r 1 (sourceBudget h E V)
  expense : sourceCost D b s h r E V ≤ W
  log : 8*D.lossZone*(E+V) ≤ C

variable (a₀ : Debit D s h b r E V W C)
    (c : Setup n s h j k b r ρ)
    {E₀ : ℝ}

include c a₀

theorem Debit.lower (h₀ : 0 ≤ E₀) (he : E₀ ≤ E) : Debit D s h b r E₀ V W C := by
  have hr := c.rpos
  have hf := force_pos h
  have hh := chargeUp_pos h
  have hq := quadRate_pos c.one c.wide.pos
  have hc := zero_le_one.trans (crowd_one c.wide.pos.le)
  have hg : 0 ≤ grow b := sq_nonneg _
  have hz := D.lossZone_pos
  have hv := a₀.vpos
  refine ⟨h₀,hv,le_trans ?_ a₀.affordable,le_trans ?_ a₀.expense,le_trans ?_ a₀.log⟩
  · unfold sourceBudget
    gcongr
  · unfold sourceCost firstCost sourceBudget
    gcongr
  gcongr

theorem Debit.shrink (h₀ : 0 ≤ δ) (he : δ ≤ 1) : Debit D s h b r (E*δ) (V*δ) (W*δ) (C*δ) := by
  have hr := c.rpos
  have hv := a₀.vpos
  have hu := a₀.epos
  have hq := quadRate_pos c.one c.wide.pos
  have hc := zero_le_one.trans (crowd_one c.wide.pos.le)
  have heq : sourceBudget h (E * δ) (V * δ) = sourceBudget h E V * δ := by
    unfold sourceBudget
    ring
  refine ⟨mul_nonneg hu h₀,mul_nonneg hv h₀,?_,?_,?_⟩
  · rw [heq]
    have hp : 0 ≤ sourceBudget h E V := by
      have := chargeUp_pos h
      unfold sourceBudget; positivity
    have hm := mul_le_of_le_one_right hp he
    refine le_trans ?_ a₀.affordable
    gcongr
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right a₀.expense h₀)
    rw [sourceCost,sourceCost,heq,mul_pow,add_mul,← mul_assoc]
    apply add_le_add
    · exact le_of_eq (by unfold firstCost; ring)
    exact mul_le_mul_of_nonneg_left (sq_le h₀ he) (by positivity)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right a₀.log h₀)
  ring

end Coarse
end Plaquette
