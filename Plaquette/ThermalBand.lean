module

public import Plaquette.ClockRow
public import Plaquette.TimeCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A finite clock bound for the oscillating part, including exactly degenerate levels. -/
@[expose] public section
noncomputable section
open Matrix Finset NormedSpace
namespace Plaquette
open scoped Matrix.Norms.L2Operator
namespace Lattice
open Tensor Local


variable {κ : Type} [Fintype κ] [DecidableEq κ]

namespace Time

open Surface
namespace Band
variable {N : ℕ} {β x y z d : ℝ}

structure Fits (β : ℝ) (N : ℕ) : Prop where
  many : 200 ≤ N
  left : 80*((N:ℝ)+1) ≤ β
  right : β ≤ 80*((N:ℝ)+2)

theorem Fits.wide (h : Fits β N) : 4176 ≤ β/2 := by
  linarith only [h.left,show 200 ≤ (N:ℝ) by exact_mod_cast h.many]

theorem Fits.thin (h : Fits β N) : β/2 ≤ 80*N := by
  linarith only [h.right,show 200 ≤ (N:ℝ) by exact_mod_cast h.many]

def K (β x y t : ℝ) := (coeff β t x y + coeff β t y x)/2

def changeK (β x y : ℝ) := K β x y 4176 - K β x y (β/2)

def energyK (β x y : ℝ) := (Real.exp (-β*x) - Real.exp (-β*y)) * (y-x)

def loadK (β x y : ℝ) (u : Fin (N+1)) := 80 * ∑ v, skip (K β x y) u v

theorem K_swap (β x y : ℝ) : K β x y = K β y x := by
  funext t; rw [K,K,add_comm]

theorem K_pos (β x y t : ℝ) : 0 < K β x y t := by
  unfold K coeff; positivity

theorem K_split (β x y t : ℝ) :
    K β x y t = Real.exp (-β*x) * (fade (y-x) t + fade (y-x) (β-t))/2 := by
  rw [K,coeff,coeff,fade,fade,mul_add,← Real.exp_add,← Real.exp_add,← Real.exp_add,
    ← Real.exp_add]
  congr 3 <;> ring

theorem K_min (β x y t : ℝ) : K β x y (β/2) ≤ K β x y t := by
  have he : fade (y-x) t * fade (y-x) (β-t) = (fade (y-x) (β/2))^2 := by
    rw [sq,← fade_add,← fade_add]; congr 1; ring
  have hh : 2*fade (y-x) (β/2) ≤ fade (y-x) t + fade (y-x) (β-t) := by
    apply le_of_sq_le_sq _ (by have := fade_pos (y-x) t; have := fade_pos (y-x) (β-t); positivity)
    nlinarith only [he,sq_nonneg (fade (y-x) t - fade (y-x) (β-t))]
  rw [K_split,K_split,show β-β/2 = β/2 by ring]
  linarith only [mul_le_mul_of_nonneg_left hh (Real.exp_pos (-β*x)).le]

theorem slope_top (h : Fits β N) (hd : 0 ≤ d) :
    fade d 4176 + fade d (β-4176) - 2*fade d (β/2) ≤
      fade d 80 * (1-fade d (80*N)) := by
  have h₁ := fade_anti hd (show β/2 ≤ β-4176 by linarith only [h.wide])
  have h₂ := fade_anti hd (show (80:ℝ) ≤ 4176 by norm_num)
  have h₃ := fade_anti hd (show β/2 ≤ 80+80*N by linarith only [h.thin])
  rw [mul_sub,mul_one,← fade_add]
  linarith only [h₁,h₂,h₃]

theorem change_top (h : Fits β N) (hxy : x ≤ y) :
    2 * changeK β x y ≤ Real.exp (-β*x)*fade (y-x) 80 * (1-fade (y-x) (80*N)) := by
  rw [changeK,K_split,K_split,show β-β/2 = β/2 by ring]
  linarith only [mul_le_mul_of_nonneg_left (slope_top h (sub_nonneg.mpr hxy))
    (Real.exp_pos (-β*x)).le]

theorem energy_eq (β x y : ℝ) :
    energyK β x y = (1-fade (y-x) β)*(Real.exp (-β*x)*(y-x)) := by
  have he : fade (y-x) β * Real.exp (-β*x) = Real.exp (-β*y) := by
    rw [fade,← Real.exp_add]; congr 1; ring
  unfold energyK; rw [← he]; ring

end Band


end Time

end Lattice
end Plaquette
