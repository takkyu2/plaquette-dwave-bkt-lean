module

public import Plaquette.RiserThreeWay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Choose a nearby electron count by maximizing the sector weight with a fixed linear penalty. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Crest
open Real
variable {N : ℕ} {j k i : ℤ} {f : ℤ → ℝ} {a b c : ℝ}

def LocalMax (f : ℤ → ℝ) (j : ℤ) :=
  0 < f j ∧ ∀ u : ℤ, f (j+u) ≤ exp (20 * |(u:ℝ)|) * f j

def Peak (f : ℤ → ℝ) (k j : ℤ) :=
  0 < f j ∧ ∀ i : ℤ, f i ≤ exp (20 * (|(i:ℝ)-k| - |(j:ℝ)-k|)) * f j

theorem peak (hp : 0 < f k) (hs : ∀ j, f j ≠ 0 → j ∈ Icc (0:ℤ) N) :
    ∃ j, Peak f k j := by
  let d (i : ℤ) := exp (-20*|(i:ℝ)-k|) * f i
  obtain ⟨j,_,hj⟩ := exists_max_image (Icc 0 (N:ℤ)) d ⟨k,hs k hp.ne'⟩
  have hh : 0 < d j := lt_of_lt_of_le (mul_pos (exp_pos _) hp) (hj k (hs k hp.ne'))
  have hp' : 0 < f j := pos_of_mul_pos_right hh (exp_pos _).le
  refine ⟨j,hp',fun i => ?_⟩
  by_cases hi : f i = 0
  · rw [hi];positivity
  have h := hj i (hs i hi)
  have hu := mul_le_mul_of_nonneg_left h (exp_pos (20*|(i:ℝ)-k|)).le
  unfold d at hu
  rwa [← mul_assoc,← mul_assoc,← exp_add,← exp_add,
    show 20*|(i:ℝ)-k| + -20*|(i:ℝ)-k| = 0 by ring,exp_zero,one_mul,
    show 20*|(i:ℝ)-k| + -20*|(j:ℝ)-k| = 20*(|(i:ℝ)-k| - |(j:ℝ)-k|) by ring] at hu

theorem Peak.close (h : Peak f k j) : LocalMax f j := by
  refine ⟨h.1,fun u => (h.2 _).trans (mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr ?_) h.1.le)⟩
  rw [Int.cast_add,add_sub_right_comm]
  linarith only [abs_add_le ((j:ℝ)-k) (u:ℝ)]

end Crest
end Plaquette
