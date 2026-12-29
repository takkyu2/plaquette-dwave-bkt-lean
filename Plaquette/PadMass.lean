module

public import Plaquette.SumPad
public import Plaquette.SidePrice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel

/-! Control of the contact correction by the energy of the spatial spreading step. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Crystal
open Plaquette.Lattice
namespace Sheet
open Flow
set_option synthInstance.maxSize 4096


variable {d k j : ℕ}


theorem rho_expand (x : Cycle d) (hk : k ≤ d) (i : Cycle d) :
    fraction d k * rho x k i ≤ rho x (k+1) i := by
  by_cases h : ∃ r, r < count d k ∧ loc x k r = i
  · obtain ⟨r,hr,rfl⟩ := h
    have hs : r+1 < count d (k+1) := by unfold count at *; omega
    rw [rho,launch_at x k (count d k) _ (min_le_right _ _) hr,← loc_shrink,rho,
      launch_at x (k+1) (count d (k+1)) _ (min_le_right _ _) hs,fraction]
    have hp := size_pos d k
    have hq := size_pos d (k+1)
    exact le_of_eq (by field_simp)
  · have hh (r : ℕ) (hr : r ∈ range (count d k)) : loc x k r ≠ i :=
      fun he => h ⟨r,mem_range.mp hr,he⟩
    rw [rho,launch,sum_eq_zero (fun r hr => by simp [atomAt,hh r hr]),mul_zero]
    exact rho_pos ..

theorem pad_expand (x : Board d) (hk : k ≤ d) (z : Board d) :
    fraction d k ^ 2 * pad x k z ≤ pad x (k+1) z := by
  have hu := mul_le_mul (rho_expand (x 0) hk (z 0)) (rho_expand (x 1) hk (z 1))
    (mul_nonneg (fraction_pos _ _).le (rho_pos ..)) (rho_pos ..)
  unfold pad field
  linarith only [hu]

theorem renovation (x : Board d) (hk : k ≤ d) :
    Time.mass (pad x k - pad x (k+1)) ≤ 2 * (1-fraction d k ^ 2) := by
  have hp := pow_le_pow_left₀ (fraction_pos d k).le (fraction_le d k) 2
  have he (z : Board d) : |pad x k z - pad x (k+1) z| ≤
      pad x k z + pad x (k+1) z - 2 * fraction d k ^ 2 * pad x k z := by
    exact abs_le.mpr ⟨by linarith only [mul_le_mul_of_nonneg_right hp (pad_pos x k z)],
      by linarith only [pad_expand x hk z]⟩
  refine (sum_le_sum fun i _ => he i).trans ?_
  rw [sum_sub_distrib,sum_add_distrib,← Finset.mul_sum,pad_mass,pad_mass]
  exact le_of_eq (by ring)

def splitPad (x y : Board d) (k : ℕ) := pad x k - pad y k

theorem switcher (x y : Board d) (k : ℕ) : splitPad x y k - splitPad x y (k+1) =
    (pad x k - pad x (k+1)) - (pad y k - pad y (k+1)) := by
  unfold splitPad; abel

theorem shift_mass (x y : Board d) (hk : k ≤ d) :
    Time.mass (splitPad x y k - splitPad x y (k+1)) ^ 2 ≤ 10000*(4*expenditure d k) := by
  have hh (u v : Signal d) : Time.mass (u-v) ≤ Time.mass u + Time.mass v := by
    simp only [Time.mass,← sum_add_distrib]
    exact sum_le_sum fun _ _ => abs_sub _ _
  rw [switcher]
  have he := (hh _ _).trans (add_le_add (renovation x hk) (renovation y hk))
  linarith only [pow_le_pow_left₀ (by unfold Time.mass; positivity) he 2,contact hk]

theorem split_breadth (x y : Board d) (k : ℕ) :
    power (splitPad x y k + splitPad x y (k+1)) ≤ 2*breadth d k := by
  have hh (z : Board d) :
      ((splitPad x y k + splitPad x y (k+1)) z)^2 ≤
        (pad x k z + pad x (k+1) z)^2 + (pad y k z + pad y (k+1) z)^2 := by
    simp only [splitPad,Pi.add_apply,Pi.sub_apply]
    linarith only [mul_nonneg (add_nonneg (pad_pos x k z) (pad_pos x (k+1) z))
      (add_nonneg (pad_pos y k z) (pad_pos y (k+1) z))]
  refine (sum_le_sum fun i _ => hh i).trans ?_
  rw [sum_add_distrib]
  linarith only [breadth_cap x k,breadth_cap y k]

end Sheet

end Crystal
end Plaquette
