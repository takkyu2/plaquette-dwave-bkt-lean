module

public import Plaquette.MicroFee
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Explicit weighted cost of a general packet at unit scale. The quadratic real contribution cancels before any absolute summation. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Seed
open scoped Classical
open Matrix Finset Test Polymer Coarse
open Height hiding flat
variable {n j k : ℕ} {X Y : Label n} {o x y : Site n} {s h b p q r : ℝ}
    {I J : Flow n} {ψ φ : Face n} {m : Site n → ℤ}

variable {w v : Word n}

def fieldCap (I : Flow n) := ∀ i x, |I i x| ≤ 33/100

def bill (s : ℝ) (w : Word n) := 34/100/s^2*weight w.1 - s^2/4*mass (Jacobi.z w.2)

def fee (s : ℝ) (w : Word n) := Real.exp (bill s w)

theorem field_cost (hI : fieldCap I) (J : Flow n) : edge J I ≤ 33/100 * weight J := by
  simp only [edge,dotProduct,weight,mass,Finset.mul_sum]
  refine sum_le_sum fun i _ => sum_le_sum fun x _ => ?_
  rw [mul_comm (33/100:ℝ)]
  exact (le_abs_self _).trans (by rw [abs_mul];exact mul_le_mul_of_nonneg_left (hI i x) (abs_nonneg _))

theorem mass_sq (m : Site n → ℤ) : mass (Jacobi.z m) ≤ ∑ x, (m x:ℝ)^2 := by
  refine sum_le_sum fun x _ => ?_
  change |(m x:ℝ)| ≤ _
  by_cases he : m x = 0
  · simp [he]
  have hl : (1:ℝ) ≤ |(m x:ℝ)| := by
    exact_mod_cast (show (1:ℤ) ≤ |m x| from Int.add_one_le_of_lt (abs_pos.mpr he))
  exact (le_mul_of_one_le_right (abs_nonneg _) hl).trans (by rw [← sq,sq_abs])

theorem real_bill (hI : fieldCap I) (J : Flow n) (hs : 1 ≤ s)
    (hh : h*s ≤ 1/500) :
    edge J I/s^2 + h*weight (realLetter s J) ≤ 34/100/s^2*weight J := by
  have hp : 0 < s := by linarith
  rw [realLetter,weight_scale,abs_of_pos (inv_pos.mpr hp)]
  field_simp
  linarith [mul_le_mul_of_nonneg_right hh (weight_nonneg J),field_cost hI J,weight_nonneg J]

theorem imag_bill (m : Site n → ℤ) (hs : 1 ≤ s) (hh : h*s ≤ 1/500) :
    -(2*Real.pi*s)^2/32 * (∑ x, (m x:ℝ)^2) + h*mass (imagLetter s m) ≤
      -(s^2/4*mass (Jacobi.z m)) := by
  have hp : 0 < s := by linarith
  have hi : h ≤ 1/500 := le_of_not_gt fun h₀ => by nlinarith
  have ha : 2*s ≤ Real.pi*s := mul_le_mul_of_nonneg_right Real.two_le_pi hp.le
  have hb : (2*s)^2 ≤ (Real.pi*s)^2 := pow_le_pow_left₀ (by positivity) ha 2
  have hc : h*(2*Real.pi*s) ≤ (2*Real.pi*s)^2/64 := by
    have h₁ : h ≤ 2*Real.pi*s/64 := by linarith
    nlinarith [mul_le_mul_of_nonneg_right h₁ (by linarith : 0 ≤ 2*Real.pi*s)]
  have ht : h*(2*Real.pi*s)+s^2/4 ≤ (2*Real.pi*s)^2/32 := by linarith
  rw [imagLetter,mass_scale,abs_of_pos (by have := Real.pi_pos;positivity)]
  linarith [mul_le_mul_of_nonneg_right ht (mass_nonneg (Jacobi.z m)),
    mul_le_mul_of_nonneg_left (mass_sq m) (show 0 ≤ (2*Real.pi*s)^2/32 by positivity)]

theorem Local.good (g : Local X w) (hI : fieldCap I) (hs : 1 ≤ s) (hh : h*s ≤ 1/500)
    (ψ : Face n) : Good s h 0 X (letter s I ψ w) (fee s w) := by
  have z := g.paid s
  refine ⟨(On.of_paid z).scale _,((Test.Bound.atom h z).scale _).mono ?_⟩
  rw [chargeFee,← mul_assoc,initial_decay,← Real.exp_add,← Real.exp_add,fee,bill,Real.exp_le_exp]
  linarith [real_bill hI w.1 hs hh,imag_bill w.2 hs hh]

end Seed
end Plaquette
