module

public import Plaquette.RushSmooth
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A volume-independent width chosen from a first absolute moment. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Charge
open Matrix NormedSpace Filter Topology
open scoped Matrix.Norms.L2Operator ComplexConjugate
variable {ι κ J : Type} [Fintype κ] [DecidableEq κ]
  {A B C D X Y W H : CM κ} {K R a b t u v : ℝ} {s : Bool} {z : ℂ}

open MeasureTheory

def moment := bill 0 * ∫ t : ℝ, |t| * density t
theorem moment_nn : 0 ≤ moment :=
  mul_nonneg (bill_pos _).le (integral_nonneg fun _ => mul_nonneg (abs_nonneg _) (density_pos _).le)

def width (K : ℝ) := (8*(1+K)*(1+moment))⁻¹
theorem width_pos (hk : 0 ≤ K) : 0 < width K := by
  have := moment_nn
  unfold width; positivity

theorem kernel_one : ∫ t, kernel 0 t = 1 := by simpa using integral_kernel 0 0

variable [Nonempty κ]
theorem small_shift (h : H.IsHermitian) (ha : 0 < a) (X : CM κ) :
    ‖smooth a 0 H X - X‖ ≤ a * ‖bracket H X‖ * moment := by
  have he : (∫ t, kernel 0 t • X) = X := by rw [integral_smul_const,kernel_one,one_smul]
  rw [smooth]
  nth_rw 2 [← he]
  rw [← integral_sub (trail_int h ..) ((bill_int 0).smul_const X)]
  refine (norm_integral_le_of_norm_le (first_int.const_mul
    (a * ‖bracket H X‖ * bill 0)) (Eventually.of_forall fun t => ?_)).trans_eq ?_
  · rw [trail,← smul_sub,norm_smul,kernel_norm]
    refine (mul_le_mul_of_nonneg_left (close h ..)
      (mul_nonneg (bill_pos _).le (density_pos _).le)).trans_eq ?_
    rw [abs_mul,abs_of_pos ha];ring
  rw [integral_const_mul,moment,mul_assoc _ (bill 0)]

theorem almost (h : H.IsHermitian) (hk : 0 ≤ K) (hs : ‖bracket H X‖ ≤ K) :
    ‖smooth (width K) 0 H X - X‖ ≤ 1/8 := by
  refine (small_shift h (width_pos hk) _).trans ?_
  have ht := moment_nn
  unfold width
  rw [mul_assoc,inv_mul_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right hs ht]

end Charge
end Plaquette
