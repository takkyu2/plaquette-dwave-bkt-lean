module

public import Plaquette.CostTile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The support factor and the inverse cost can both be paid per marked edge. -/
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

namespace Coat
open Pool Coarse.Choices Harmonic Filter Topology
variable {a z t l d ε : ℝ} {i N M : ℕ} {w : Winding} {π₀ : Picture n}

variable {F H : Errors n} {G : ℤ → ℝ} {A B : Part n} {u v b c : Current n}

def leak : ℝ := 1 / 10^14
theorem leak_pos : 0 < leak := by unfold leak;positivity

theorem region_size (A : Part n) : (region seats A).card ≤ 2*A.card := by
  refine (card_biUnion_le ..).trans ((sum_le_sum (g:=fun _ => 2) ?_).trans_eq ?_)
  · exact fun e _ => card_le_two
  simp [mul_comm]

theorem ramp_large (ha : Big a) : 1 ≤ Circuit.ramp a := by
  unfold Circuit.ramp
  linarith [ha.weight_large]

theorem marked_cost (ha : Big a) :
    boost a ^ 2 * Circuit.ramp a ^ 2 * (small a * rent a) * Real.exp 1 ≤ leak := by
  have hu := small_pos ha
  have hv := rent_pos a
  have hr : 0 < Circuit.ramp a := zero_lt_one.trans_le (ramp_large ha)
  have hb : 0 < boost a := zpow_pos ha.pos _
  unfold small leak
  field_simp
  linarith [Real.exp_one_lt_d9]

def costPart (a : ℝ) (F : Errors n) (N i : ℕ) (A : Part n) :=
  ∑ u ∈ box A N, ∑ v ∈ box A (Theta.breadth i),
    (kit n N (Theta.breadth i)).tax a (store F (inverse a i)) (A,u,v)

theorem budget.part (hf : budget a F) (ha : Big a) (N i : ℕ) (hA : A.Nonempty) :
    costPart a F N i A * Real.exp 1 ^ A.card ≤ leak ^ A.card := by
  have hb : 1 ≤ boost a := one_le_zpow₀ ha.one (by decide)
  have hr := ramp_large ha
  have hh : 0 ≤ boost a ^ 2 * Circuit.ramp a ^ (region seats A).card := by positivity
  refine le_trans ?_ (pow_le_pow_left₀
    (show 0 ≤ boost a ^ 2 * Circuit.ramp a ^ 2 * (small a * rent a) * Real.exp 1 by
      have := rent_pos a; have := small_pos ha;positivity) (marked_cost ha) A.card)
  rw [mul_pow,mul_pow,mul_pow,mul_pow,← pow_mul (Circuit.ramp a)]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (Real.exp_pos _).le _)
  have he := mul_le_mul_of_nonneg_left (hf.paid ha A N i) hh
  refine le_trans (le_trans (le_of_eq ?_) he) ?_
  · simp only [costPart,mul_sum];rfl
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (le_self_pow₀ (one_le_pow₀ hb) (card_pos.mpr hA).ne')
      (pow_le_pow_right₀ hr (region_size A)) (by positivity) (by positivity))
    (by have := rent_pos a; have := small_pos ha; positivity)

end Coat

end Seed
end Plaquette
