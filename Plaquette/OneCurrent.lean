module

public import Plaquette.LineFlow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.GCongr

/-! Discrete flux from one centered interval to the next, with the wrapped endpoint counted once. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Crystal
namespace Flow
set_option synthInstance.maxSize 4096


variable {d : ℕ}


def slope (k i : ℕ) : ℝ := 2*(i:ℝ)-(2*(k:ℝ)+1)
def pref (d k : ℕ) : ℝ :=
  if k = d then ((2*(k:ℝ)+1)*2*(2*k+2))⁻¹ else ((2*(k:ℝ)+1)*(2*k+3))⁻¹

theorem pref_pos (d k : ℕ) : 0 < pref d k := by unfold pref; split <;> positivity

theorem pref_le (d k : ℕ) : pref d k ≤ ((2*(k:ℝ)+1)*(2*k+3))⁻¹ := by
  unfold pref
  split
  · apply inv_anti₀ (by positivity)
    ring_nf; linarith [Nat.cast_nonneg (α := ℝ) k,sq_nonneg (k:ℝ)]
  · exact le_rfl

def send (x : Cycle d) (k : ℕ) :=
  launch x (k+1) (2*k+2) (fun i => pref d k * slope k i)

theorem telescope (k : ℕ) (f : ℕ → ℝ) :
    (∑ i ∈ range (2*k+2), slope k i * (f i - f (i+1))) =
      2 * (∑ i ∈ range (2*k+1), f (i+1)) - (2*(k:ℝ)+1)*(f 0 + f (2*k+2)) := by
  simp only [mul_sub,sum_sub_distrib]
  rw [sum_range_succ',sum_range_succ (fun i => slope k i * f (i+1)) (2*k+1)]
  have he : (∑ i ∈ range (2*k+1), slope k (i+1)*f (i+1)) =
      (∑ i ∈ range (2*k+1), slope k i*f (i+1)) + 2*(∑ i ∈ range (2*k+1), f (i+1)) := by
    rw [Finset.mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [slope,slope,Nat.cast_succ]; ring
  rw [he]
  unfold slope
  push_cast
  ring

theorem rho_pair (x : Cycle d) (k : ℕ) (f : Cycle d → ℝ) :
    (∑ y, rho x k y * f y) =
      (size d k)⁻¹ * ∑ i ∈ range (count d k), f (loc x k i) := by
  rw [rho,launch_pair,Finset.mul_sum]

theorem send_cost (x : Cycle d) {k : ℕ} (hk : k ≤ d) (f : Cycle d → ℝ) :
    (∑ y, send x k y * (f y - f (y+1))) =
      (∑ y, rho x k y * f y) - ∑ y, rho x (k+1) y * f y := by
  let g (i : ℕ) := f (loc x (k+1) i)
  have h1 : (∑ y, send x k y * (f y - f (y+1))) =
      pref d k * (2 * (∑ i ∈ range (2*k+1), g (i+1)) - (2*(k:ℝ)+1)*(g 0 + g (2*k+2))) := by
    rw [send,launch_pair,← telescope]
    simp only [g,loc_next,Finset.mul_sum,mul_assoc]
  rw [h1,rho_pair,rho_pair,count_of_le hk,size_of_le hk]
  have h2 : ∀ i, f (loc x k i) = g (i+1) := fun i => by rw [← loc_shrink x k i]
  simp only [h2]
  rcases hk.eq_or_lt with hk|hk
  · subst d
    rw [count_last,size_last,show 2*(k+1) = 2*k+1+1 by omega,
      sum_range_succ' (fun i => f (loc x (k+1) i)) (2*k+1)]
    have he : g (2*k+2) = g 0 := by
      unfold g; rw [show 2*k+2 = 2*(k+1) by omega,loc_wrap]
    rw [he,pref,ite_eq_left rfl]
    change _ = _ - _ * ((∑ i ∈ range (2*k+1), g (i+1)) + g 0)
    field_simp; ring
  · rw [count_of_le hk,size_of_le hk,show 2*(k+1)+1 = 2*k+2+1 by omega,
      sum_range_succ (fun i => f (loc x (k+1) i)) (2*k+2)]
    rw [sum_range_succ' (fun i => f (loc x (k+1) i)) (2*k+1),pref,ite_eq_right hk.ne,
      Nat.cast_succ]
    change _ = _ - _ * ((∑ i ∈ range (2*k+1), g (i+1)) + g 0 + g (2*k+2))
    field_simp; ring

end Flow

end Crystal
end Plaquette
