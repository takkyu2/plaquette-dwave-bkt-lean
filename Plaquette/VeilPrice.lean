module

public import Plaquette.Veil
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The total Möbius norm of the excluded part is small in a volume independent mark norm. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Veil
open scoped Classical
open Harmonic Polymer Seed.Coat Filter Topology
variable {n : ℕ} {A B T U : Part n} {w : Winding} {e f : Bond n}
  {j k : Current n} {x y : Site n} {p q r a b d : ℝ}

def cap : ℝ := 1 / 10^16
theorem cap_pos : 0 < cap := by norm_num [cap]
theorem cap_lt : cap < 1 := by norm_num [cap]
def volume (n : ℕ) : ℝ := 2 * (Fintype.card (Bond n):ℝ) * leak / 2^side n
def loss (n : ℕ) := Real.exp (volume n) - 1

theorem weight_paid (h : A.Nonempty) :
    (2:ℝ)^side n * weight cap A * Real.exp 1 ^ A.card ≤ leak ^ A.card := by
  by_cases hc : A.card < side n
  · rw [weight_vanish h hc, mul_zero,zero_mul];exact pow_nonneg leak_pos.le _
  have hp : 0 ≤ 2 * cap := mul_nonneg (by norm_num) cap_pos.le
  have he : (2:ℝ)*(2*cap)*Real.exp 1 ≤ leak := by
    unfold leak cap
    linarith only [Real.exp_one_lt_d9]
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) he _)
  rw [mul_pow,mul_pow]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact mul_le_mul (pow_le_pow_right₀ (by norm_num) (le_of_not_gt hc)) (weight_le cap_pos.le _)
    (mul_nonneg (norm_nonneg _) (pow_nonneg cap_pos.le _)) (by positivity)

theorem connected (n : ℕ) : ∑ A ∈ pieces n, weight cap A ≤ volume n := by
  have h := flat_law (near n) (D:=univ) (d:=fun _ => leak) (fun _ _ => leak_pos.le)
  rw [volume,le_div_iff₀ (by positivity),mul_comm]
  refine le_trans (h.region (r:=fun _ => 1) (fun _ _ => leak_pos.le) (fun x _ => incidence x)
    (Subset.refl univ) ?_ ?_) ?_
  · intro A hA
    have hh := mem_zones.mp hA
    obtain ⟨e,he⟩ := hh.2.1
    exact ⟨hh.1,hh.2,e,mem_univ _,he⟩
  · intro A hA
    simp only [prod_const,Polymer.flat]
    exact weight_paid (mem_zones.mp hA).2.1
  simp [mul_assoc]

theorem all_weight (n : ℕ) :
    ∑ A ∈ (univ : Part n).powerset, weight cap A ≤ Real.exp (volume n) := by
  rw [← Polymer.total,(weight_factor n cap).collect]
  have hp (A : Part n) : 0 ≤ weight cap A := mul_nonneg (norm_nonneg _) (pow_nonneg cap_pos.le _)
  refine le_trans ?_ (Real.exp_le_exp.mpr (connected n))
  rw [Real.exp_sum]
  refine le_trans (b:=∏ A ∈ pieces n, (1+weight cap A)) ?_
    (prod_cost (fun A _ => by linarith [hp A]) (fun A _ => by rw [add_comm];exact Real.add_one_le_exp _))
  rw [prod_one_add]
  refine sum_le_sum fun S _ => ?_
  unfold Polymer.term
  split
  · exact le_rfl
  exact prod_nonneg fun _ _ => hp _

end Veil
end Plaquette
