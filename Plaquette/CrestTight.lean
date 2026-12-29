module

public import Plaquette.CrestShort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Only a two-particle comparison at the selected count is needed for the final local ratio. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Crest
open Real
variable {N : ℕ} {j k i : ℤ} {f : ℤ → ℝ} {a b c : ℝ}

def Cheap (f : ℤ → ℝ) (j : ℤ) :=
  ∀ t : ℤ, |(t:ℝ)| ≤ 8 → f (j+t) ≤ exp 200 * f j

theorem LocalMax.cheap (h : LocalMax f j) : Cheap f j := by
  intro t ht
  exact (h.2 t).trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith)) h.1.le)

theorem Peak.lower (h : Peak f k j) (hj : k+2 ≤ j) : f (j-2) ≤ exp (-40) * f j := by
  refine (h.2 _).trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) h.1.le)
  have hh : (k:ℝ) + 2 ≤ j := by exact_mod_cast hj
  push_cast
  rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ j-2-k),abs_of_nonneg (by linarith : (0:ℝ) ≤ j-k)]
  linarith

theorem Peak.upper (h : Peak f k j) (hj : j+2 ≤ k) : f (j+2) ≤ exp (-40) * f j := by
  refine (h.2 _).trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) h.1.le)
  have hh : (j:ℝ) + 2 ≤ k := by exact_mod_cast hj
  push_cast
  rw [abs_of_nonpos (by linarith : (j:ℝ)+2-k ≤ 0),abs_of_nonpos (by linarith : (j:ℝ)-k ≤ 0)]
  linarith

theorem tight (hp : 0 < f k) (hs : ∀ j, f j ≠ 0 → j ∈ Icc (0:ℤ) N)
    (hu : Charge.Ladder.smoothness f N)
    (hk : (N:ℝ)/4 ≤ k) (hK : (N:ℝ)/4 ≤ (N:ℝ)-k)
    (hd : ∀ j, 0 < f j → Cheap f j → k ≤ j → exp (-40) * f j < f (j-2))
    (he : ∀ j, 0 < f j → Cheap f j → j ≤ k → exp (-40) * f j < f (j+2)) :
    Cheap f k := by
  obtain ⟨j,h⟩ := peak hp hs
  have h₁ : j < k + 2 := lt_of_not_ge fun hh =>
    (hd _ h.1 h.close.cheap (by omega)).not_ge (h.lower hh)
  have h₂ : k < j + 2 := lt_of_not_ge fun hh =>
    (he _ h.1 h.close.cheap (by omega)).not_ge (h.upper hh)
  have hh := h.short hp (by omega) hu hk hK
  intro t ht
  refine (h.2 _).trans ((mul_le_mul_of_nonneg_left hh (exp_pos _).le).trans ?_)
  rw [← mul_assoc,← exp_add,Int.cast_add,add_sub_cancel_left]
  exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith [abs_nonneg ((j:ℝ)-k)])) hp.le

end Crest
end Plaquette
