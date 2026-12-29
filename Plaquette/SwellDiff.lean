module

public import Plaquette.SwellScore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! An explicit telescoping correction absorbs one endpoint of each interval. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Horizon
open Filter Topology Harmonic Test Height Coarse.Background
open Coarse hiding square
variable {n d m k : ℕ} {u w : Winding} {U V ε a z : ℝ}

open PairLimit Coarse.Choices
variable {K M p α b t L : ℝ} {x y : Site n} {i : Bool}

def assignment (b : Bool) (j : ℤ) :=
  if (decide (0 ≤ j)) = b then c ((j:ℝ)+1) else 0
def corrected (b : Bool) (K : ℝ) (j : ℤ) :=
  step K j - assignment b (j-1) * single K (j-1) + assignment b j * single K j

theorem common_bounds (j : ℤ) :
    999/1000*(j:ℝ)^2 - 1000 ≤ c j ∧ c j ≤ 1001/1000*(j:ℝ)^2 + 1000 ∧
    999/1000*(j:ℝ)^2 - 1000 ≤ c ((j:ℝ)+1) ∧
    c ((j:ℝ)+1) ≤ 1001/1000*(j:ℝ)^2 + 1000 := by
  unfold c
  refine ⟨?_,?_,?_,?_⟩ <;> nlinarith only [sq_nonneg ((j:ℝ)-250),sq_nonneg ((j:ℝ)+250),
    sq_nonneg ((j:ℝ)-750),sq_nonneg ((j:ℝ)+750)]

theorem corrected_range (hK : 0 < K) (j : ℤ) :
    999/1000*PairLimit.weighted K j - 1000*single K j ≤ corrected false K j ∧
    corrected true K j ≤ 1001/1000*PairLimit.weighted K j + 1000*single K j := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := common_bounds j
  have hp := (single_pos K j).le
  have hm := mul_le_mul_of_nonneg_right h₁ hp
  have hn := mul_le_mul_of_nonneg_right h₂ hp
  have hu := mul_le_mul_of_nonneg_right h₃ hp
  have hv := mul_le_mul_of_nonneg_right h₄ hp
  simp only [PairLimit.weighted,corrected,assignment,Int.cast_sub,Int.cast_one,sub_add_cancel]
  by_cases h : 0 < j
  · simp [show 1 ≤ j by omega,h.le]
    obtain ⟨hl,hr⟩ := pos_step hK h.le
    constructor <;> linarith
  obtain ⟨hl,hr⟩ := neg_step hK (le_of_not_gt h)
  rcases eq_or_lt_of_le (le_of_not_gt h) with h₀|h₀
  · subst j
    norm_num [step,c]
    constructor <;> linarith [single_pos K 0]
  simp [show ¬1 ≤ j by omega,not_le.mpr h₀]
  constructor <;> linarith

end Horizon
end Plaquette
