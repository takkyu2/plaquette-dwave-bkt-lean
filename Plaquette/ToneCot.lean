module

public import Plaquette.ToneTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel

/-! A telescoping trigonometric sum gives the odd harmonic increments, uniformly up to half the torus. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Height
namespace Diagonal
open Matrix Real Filter Topology
open scoped ComplexConjugate
set_option synthInstance.maxSize 4096
variable {n : ℕ}


def pitch (n k : ℕ) := π*(2*k+1)/(2*side n)

theorem pitch_low (n k : ℕ) : 0 < pitch n k := by
  unfold pitch side;positivity

theorem pitch_high {k : ℕ} (hk : 2*(k+1) ≤ side n) : pitch n k < π/2 := by
  have h : 2*(k:ℝ)+1 < side n := by exact_mod_cast (show 2*k+1 < side n by omega)
  have hL := Lpos n
  rw [pitch,div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_lt_mul_of_pos_left h pi_pos]

theorem cos_odd (k : ℕ) (x : ℝ) : cos ((2*(k:ℝ)+1)*π-x) = -cos x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ,show (2*((k:ℝ)+1)+1)*π-x = ((2*k+1)*π-x) + 2*π by ring,
      cos_add_two_pi,ih]

theorem sin_sum (n k : ℕ) :
    (∑ r : Coord n, tone k r) * sin (pitch n k) = cos (pitch n k) := by
  let z := pitch n k
  let f (j : ℕ) := cos (2*j*z-z)
  have hk (j : ℕ) :
      2 * sin ((2*(k:ℝ)+1)*(π*j/side n)) * sin z = f j - f (j+1) := by
    rw [show (2*(k:ℝ)+1)*(π*j/side n) = 2*j*z by unfold z pitch; ring]
    unfold f
    rw [Nat.cast_succ,show 2*((j:ℝ)+1)*z-z = 2*j*z+z by ring,cos_add,cos_sub]
    ring

  have he := sum_congr (s₁ := range (side n)) rfl (fun j _ => hk j)
  rw [← Finset.sum_mul,← Finset.mul_sum,sum_range_sub'] at he
  have hs : f (side n) = -cos z := by
    have hL := Lpos n
    have hh : 2*(side n:ℝ)*z = (2*(k:ℝ)+1)*π := by
      unfold z pitch;field_simp
    unfold f
    rw [hh,cos_odd]
  have h₀ : f 0 = cos z := by simp [f]
  rw [hs,h₀] at he
  unfold tone ang
  rw [by_value (n:=n) (fun j => sin ((2*(k:ℝ)+1)*(π*j/side n)))]
  change _ * sin z = cos z
  linarith only [he]

theorem cot_diff {z : ℝ} (hz : 0 < z) (hu : z < π/2) :
    |cos z / sin z - 1 / z| ≤ 1 := by
  have hc := cos_pos_of_mem_Ioo (show z ∈ Set.Ioo (-(π/2)) (π/2) from ⟨by linarith,hu⟩)
  have hs := sin_pos_of_pos_of_lt_pi hz (by linarith)
  have h₁ : z*cos z ≤ sin z := by
    have h := le_tan hz.le hu
    rwa [tan_eq_sin_div_cos,le_div_iff₀ hc] at h
  have h₂ : 1 - cos z ≤ sin z := by
    nlinarith only [sin_sq_add_cos_sq z,mul_pos hs hc,hs,hc]
  rw [abs_le]
  constructor
  · field_simp
    linarith only [mul_le_mul_of_nonneg_left h₂ hz.le,sin_lt hz]
  field_simp
  linarith only [h₁,mul_pos hz hs]

end Diagonal
end Height
end Plaquette
