module

public import Plaquette.Twist
public import Plaquette.LinkGauge
public import Plaquette.Phasor
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Spreading an arbitrary complex pair twist evenly along its axis. -/
@[expose] public section
noncomputable section
open Matrix Finset NormedSpace
open scoped ComplexConjugate
namespace Plaquette
namespace Flux

variable {n : ℕ}

def weight (i : Bool) (e : Bond n) : ℝ := if e.2 = i then 1 / (2 * side n) else 0

def chart (i : Bool) (x : Site n) : ℝ := (coord i x).val / (side n : ℝ)

theorem side_pos (n : ℕ) : 0 < (side n : ℝ) := by unfold side; positivity

theorem shift (i : Bool) (e : Bond n) :
    weight i e = ((cross i (e,false) : ℝ) + (chart i (tip e) - chart i e.1)) / 2 := by
  have hp := side_pos n
  unfold weight chart cross
  rw [coord_tip]
  by_cases h : e.2 = i
  · rw [ite_eq_left h,ite_eq_left h,plus_one_val]
    by_cases hh : (coord i e.1).val + 1 = side n
    · have he : ((coord i e.1).val : ℝ) + 1 = side n := by exact_mod_cast hh
      simp only [h,hh,and_self,ite_true,Bool.false_eq_true,ite_false,Int.cast_one,Nat.cast_zero]
      field_simp
      linarith
    · simp only [h,hh,and_false,ite_false,Int.cast_zero]
      rw [Nat.cast_add (coord i e.1).val 1,Nat.cast_one]
      field_simp
      ring
  · simp [h]

theorem weight_sq (i : Bool) (e : Bond n) :
    weight i e ^ 2 ≤ 1 / (4 * (side n : ℝ)^2) := by
  have hp := side_pos n
  unfold weight
  split
  · apply le_of_eq; rw [div_pow,mul_pow]; norm_num
  · rw [zero_pow (by decide : 2 ≠ 0)]
    positivity

theorem weight_sum (i : Bool) (n : ℕ) :
    ∑ e : Bond n, weight i e ^ 2 ≤ 1/2 := by
  have hp := side_pos n
  refine (sum_le_sum (s := univ) fun e _ => weight_sq i e).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,card_univ,card_bond,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  field_simp
  norm_num

def angle (a : ℝ) (z : ℂ) := z * ↑a * Complex.I

def wire (i : Bool) (z : ℂ) (e : Bond n) := angle (weight i e) z

theorem shift_complex (i : Bool) (z : ℂ) (e : Bond n) :
    wire i z e = (z • seam i) e +
      z * (Complex.I / 2) * (↑(chart i (tip e) - chart i e.1) : ℂ) := by
  simp only [wire,angle,shift,Pi.smul_apply,smul_eq_mul,seam,Complex.ofReal_div,
    Complex.ofReal_add,Complex.ofReal_intCast,Complex.ofReal_ofNat]
  ring

variable {P I E : Type} [Fintype P] [DecidableEq P] [Fintype I] [Fintype E]

theorem spread (c : Cell P I E) (n : ℕ) (k : Option ℕ) (β : ℝ) (i : Bool) (z : ℂ) :
    (exp (gen (localGen c k β n) (edgeGen c k β) 1 (wire i z))).trace =
      phaseZ c n k β i z := by
  have h := chg_partition (z * (Complex.I / 2)) c k β (chart i) 1 (z • seam i)
    (wire i z : LinkField n) (fun e _ => shift_complex i z e)
  simpa only [phaseZ,twistedTrace,allTrace,linkTrace,liftR_one,mul_one] using h

end Flux
end Plaquette
