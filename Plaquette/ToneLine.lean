module

public import Plaquette.ToneOdd
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel

/-! Transverse partial Fourier transform of the discrete Green kernel. -/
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


theorem sum_C (a : Coord n) : ∑ p, C (p*a) = if a = 0 then (side n:ℝ) else 0 := by
  simp only [C,← Complex.re_sum,e_sum,size]
  split <;> simp

def line (q a : Coord n) := (∑ p, C (p*a)/lam (p,q)) / side n

theorem sine_zero (q a : Coord n) : (∑ p, S (p*a)/lam (p,q)) = 0 := by
  have h := Equiv.sum_comp (Equiv.neg (Coord n)) (fun p => S (p*a)/lam (p,q))
  simp only [Equiv.neg_apply,neg_mul,S_neg,neg_div,lam,C_neg,sum_neg_distrib] at h
  unfold lam
  linarith

theorem pole_line (a b : Coord n) :
    pole 0 (a,b) = (∑ q, line q a * C (q*b))/side n := by
  rw [← green_eq,green,vol,Fintype.sum_prod_type,sum_comm,sq,div_mul_eq_div_div]
  congr 1
  rw [Finset.sum_div]
  refine sum_congr rfl fun q _ => ?_
  have h (p : Coord n) : wave (p,q) (a,b)/lam (p,q) =
      C (p*a)/lam (p,q) * C (q*b) - S (p*a)/lam (p,q) * S (q*b) := by
    rw [wave,phase,C_add]
    simp only
    ring
  simp only [h,sum_sub_distrib,← Finset.sum_mul,sine_zero,zero_mul,sub_zero,line]
  ring

def mass (q : Coord n) := 2 * (1-C q)

theorem mass_pos {q : Coord n} (hq : q ≠ 0) : 0 < mass q :=
  mul_pos (by norm_num) (sub_pos.mpr (lt_of_le_of_ne
    (le_trans (le_abs_self _) (abs_C q)) (mt C_eq_one.mp hq)))

theorem line_total (q : Coord n) : ∑ a, line q a = (mass q)⁻¹ := by
  have h := Lpos n
  simp only [line,← Finset.sum_div]
  rw [sum_comm]
  have hc (p : Coord n) : (∑ a, C (p*a)) = if p = 0 then (side n:ℝ) else 0 := by
    simpa only [mul_comm p] using sum_C p
  simp only [← Finset.sum_div,hc,ite_div,zero_div,sum_ite_eq',mem_univ,ite_true,lam,C_zero,mass]
  rw [show (2:ℝ)-1 = 1 by norm_num]
  field_simp

theorem line_even (q a : Coord n) : line q (-a) = line q a := by simp [line]

theorem line_eq {q : Coord n} (hq : q ≠ 0) (a : Coord n) :
    (2+mass q)*line q a - line q (a+1) - line q (a-1) =
      if a = 0 then 1 else 0 := by
  have h (p : Coord n) :
      (2+mass q)*(C (p*a)/lam (p,q)) -
      C (p*(a+1))/lam (p,q) - C (p*(a-1))/lam (p,q) = C (p*a) := by
    have hn : lam (p,q) ≠ 0 := mt (lam_zero _).mp (by simp [Prod.ext_iff,hq])
    rw [mul_add,mul_one,mul_sub,mul_one,C_add,C_sub]
    field_simp
    rw [lam,mass]
    ring
  unfold line
  rw [← mul_div_assoc,← sub_div,← sub_div,Finset.mul_sum,← sum_sub_distrib,
    ← sum_sub_distrib,sum_congr rfl (fun p _ => h p),sum_C]
  split
  · exact div_self (Lpos n).ne'
  exact zero_div _

end Diagonal
end Height
end Plaquette
