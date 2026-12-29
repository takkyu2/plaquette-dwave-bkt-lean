module

public import Plaquette.ToneUnit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel

/-! The Poisson kernel sampled at all L-th roots of unity. -/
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


theorem exp_nat (j : ℕ) :
    e (j : Coord n) = Complex.exp (((2*π*j/side n:ℝ):ℂ)*Complex.I) := by
  have h := ZMod.stdAddChar_coe (N:=side n) (j:ℤ)
  push_cast at h
  rw [e,h]
  push_cast
  congr 1
  ring

theorem e_pow (p : Coord n) (j : ℕ) : e p ^ j = e (p*(j:Coord n)) := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ,ih,← e_add,Nat.cast_succ,mul_add,mul_one]

theorem e_top (p : Coord n) : e p ^ side n = 1 := by
  rw [e_pow,ZMod.natCast_self,mul_zero,e_zero]

theorem sum_orbit (b : ℂ) (n : ℕ) :
    (∑ p : Coord n, ∑ j ∈ range (side n), (b*e p)^j) = (side n:ℂ) := by
  rw [sum_comm]
  simp only [mul_pow,e_pow,← Finset.mul_sum,e_sum,size]
  rw [sum_eq_single_of_mem 0 (mem_range.mpr (by unfold side;omega))]
  · simp
  intro j hj hj0
  have h : (j : Coord n) ≠ 0 := by
    intro h
    apply hj0
    simpa [ZMod.val_natCast_of_lt (mem_range.mp hj)] using congrArg ZMod.val h
  simp [h]

def disk (z : ℂ) := 2 * (1-z)⁻¹ - 1

theorem sum_disk (b : ℂ) (hb : ‖b‖ < 1) (n : ℕ) :
    (∑ p : Coord n, (disk (b*e p) - 1)) * (1-b^side n) = 2 * side n * b^side n := by
  have h (p : Coord n) :
      (disk (b*e p)-1) * (1-b^side n) =
        2 * (∑ j ∈ range (side n), (b*e p)^j) - 2 * (1-b^side n) := by
    have hn : (1-b*e p) ≠ 0 := sub_ne_zero.mpr (by
      intro hh
      have hh' := congrArg norm hh
      rw [norm_one,norm_mul,e_unit,mul_one] at hh'
      exact hb.ne hh'.symm)
    have he := geom_sum_mul_neg (b*e p) (side n)
    rw [mul_pow,e_top,mul_one] at he
    rw [disk,← he]
    field_simp
    ring
  rw [Finset.sum_mul]
  simp only [h,sum_sub_distrib,← Finset.mul_sum,sum_orbit,sum_const,card_univ,
    size,nsmul_eq_mul]
  ring

theorem bound_disk (b : ℂ) (hb : ‖b‖ < 1) (n : ℕ) :
    |∑ p : Coord n, ((disk (b*e p)).re - 1)| * (1-‖b‖^side n) ≤
      2 * side n * ‖b‖^side n := by
  have h := congrArg norm (sum_disk b hb n)
  simp only [norm_mul,norm_pow,Complex.norm_natCast,Complex.norm_ofNat] at h
  have hu := Complex.abs_re_le_norm (∑ p : Coord n, (disk (b*e p)-1))
  simp only [Complex.re_sum,Complex.sub_re,Complex.one_re] at hu
  have hv := norm_sub_norm_le (1:ℂ) (b^side n)
  rw [norm_one,norm_pow] at hv
  rw [← h]
  exact mul_le_mul hu hv (sub_nonneg.mpr (pow_le_one₀ (norm_nonneg _) hb.le)) (norm_nonneg _)

end Diagonal
end Height
end Plaquette
