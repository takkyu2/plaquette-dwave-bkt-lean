module

public import Plaquette.FiniteSupport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! An isolated input with nonzero total charge has an extra scale-independent exponential gain. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Test
open Height

variable {n : ℕ} {X Y : Label n} {a j k : ℕ} {s h M N : ℝ} {z w : Tagged n}
variable {m l : ℤ} {I J : Flow n} {η ξ : Face n} {p q u v : ℝ}
variable {o : Site n} {b : ℝ} {T : Tagged n → ℂ}

def damp (s : ℝ) := Real.exp (-Real.pi^2*s^2/(16*(2*103+25)^2))

theorem damp_pos (s : ℝ) : 0 < damp s := Real.exp_pos _

theorem Paid.support (d : Paid s j X z m I η p q) (hX : SmallAt j X o) :
    Within o (103*spanR j) η := by
  intro y hy
  by_contra hn
  have he := ((d.imagPart.center hX.localFit).locality y hn).center
  have := span_pos j
  unfold margin at he; omega

theorem price_nonzero (g : Zoom n j k b) (hs : 0 < s)
    (d : Paid s j X z m I η p q) (hX : SmallAt j X o) (hm : m ≠ 0) :
    ‖cook (part n j k) z‖ * chargeFee h k I p q ≤ damp s * chargeFee h j I p q := by
  have h₀ : ∑ x, η x ≠ 0 := by rw [d.total]; positivity
  have hv : Quantized s η := ⟨m,d.total⟩
  have he := nonzero_heat g.scale_lt I hv h₀ (d.support hX)
  rw [d.write,cook_eq (part_symm ..),chargeFee,chargeFee,← mul_assoc,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  rw [mul_comm (damp s)]
  norm_num [damp] at he ⊢
  exact he

theorem test_nonzero (g : Zoom n j k b) (hs : 0 < s)
    (d : Paid s j X z m I η p q) (hX : SmallAt j X o) (hm : m ≠ 0)
    (H : Guard s h k X T M) :
    ‖cook (part n j k) z * T z‖ ≤ M * damp s * chargeFee h j I p q := by
  rw [norm_mul]
  refine (mul_le_mul_of_nonneg_left (H.le (d.next g.scale_lt.le)) (norm_nonneg _)).trans ?_
  rw [mul_left_comm,mul_assoc M (damp _)]
  exact mul_le_mul_of_nonneg_left (price_nonzero g hs d hX hm) H.nonneg

def neutralOnly (T : Tagged n → ℂ) (z : Tagged n) := if z.1 = 0 then T z else 0

theorem Regular.neutralOnly (h : Regular T) : Regular (neutralOnly T) := by
  intro m
  by_cases h₀ : m = 0
  · simpa only [Test.neutralOnly,ite_eq_left h₀] using h m
  simp only [Test.neutralOnly,ite_eq_right h₀]
  exact fun _ => analyticAt_const

theorem Regular.const (n : ℕ) (c : ℂ) : Regular (fun _ : Tagged n => c) :=
  fun _ _ => analyticAt_const

def clear (z : Tagged n) := if z.1 = 0 then (1:ℂ) else 0
def fixed (P : Packet n) := act P clear

theorem clear_regular (n : ℕ) : Regular (clear (n:=n)) :=
  (Regular.const n 1).neutralOnly

theorem clear_test (s : ℝ) (hh : 0 ≤ h) (j : ℕ) (X : Label n) :
    Guard s h j X clear 1 := by
  refine ⟨clear_regular _,zero_le_one,?_⟩
  intro z m I η p q d
  rw [one_mul]
  refine le_trans ?_ ((credit_one j I).trans (d.fee hh))
  unfold clear; split <;> simp

theorem Bound.fixed_value {P : Packet n} (d : Bound s h j X P N) (hh : 0 ≤ h) :
    ‖fixed P‖ ≤ N := by
  simpa only [fixed,one_mul] using d.cost (clear_test s hh j X)

end Test
end Plaquette
