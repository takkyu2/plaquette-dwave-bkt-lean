module

public import Plaquette.SprigNorm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Uniform product difference when the error per step has a summable majorant. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Coarse
open scoped Classical
open Polymer Test
open Height hiding flat
namespace Sprig
open Loam Scale

variable {n j k d i m : ℕ} {X Y : Label n} {o x y : Site n} {F G : Batch n}
    {s h b r ρ T U l₀ u₀ E V W C M B A C₀ t ε : ℝ} {v : State n}
    {q : ℝ → ℝ} {D H : Background n} {J : ℕ → ℕ} {p : ℕ → State n}
    {x₀ : ℝ} {P₀ : ℝ → Batch n}


def billAt (i : ℕ) := Real.exp (4-4*(1/2:ℝ)^i)
def gapAt (ε : ℝ) (i : ℕ) := 4*ε-4*ε*(3/4:ℝ)^i

theorem bill_step (i : ℕ) : billAt (i+1) = billAt i * Real.exp (2*(1/2:ℝ)^i) := by
  unfold billAt
  rw [← Real.exp_add,pow_succ]
  congr 1
  ring

theorem gap_step (i : ℕ) (ε : ℝ) :
    gapAt ε (i+1) = gapAt ε i + ε*(3/4:ℝ)^i := by
  unfold gapAt
  rw [pow_succ]
  ring

variable {u w : ℕ → ℂ}

theorem major (hu : ∀ i < m, ‖u i‖ ≤ Real.exp (2*(1/2:ℝ)^i)) :
    ‖∏ i ∈ range m, u i‖ ≤ billAt m := by
  induction m with
  | zero => simp [billAt]
  | succ m ih =>
    rw [bill_step,prod_range_succ,norm_mul]
    exact mul_le_mul (ih fun i hi => hu i (by omega)) (hu m (by omega))
      (norm_nonneg _) (Real.exp_pos _).le

theorem product_gap
    (hu : ∀ i < m, ‖u i‖ ≤ Real.exp (2*(1/2:ℝ)^i))
    (hw : ∀ i < m, ‖w i‖ ≤ Real.exp (2*(1/2:ℝ)^i))
    (hg : ∀ i < m, ‖u i-w i‖ ≤ ε*(3/4:ℝ)^i) :
    ‖(∏ i ∈ range m, u i) - ∏ i ∈ range m, w i‖ ≤ billAt m * gapAt ε m := by
  induction m with
  | zero => simp [gapAt]
  | succ m ih =>
    have h := ih (fun i hi => hu i (by omega)) (fun i hi => hw i (by omega))
      (fun i hi => hg i (by omega))
    have hh := major (m:=m) (u:=w) fun i hi => hw i (by omega)
    have ht : 0 ≤ billAt m := (Real.exp_pos _).le
    have hb : billAt m ≤ billAt (m+1) := by
      rw [bill_step]
      exact le_mul_of_one_le_right ht (Real.one_le_exp_iff.mpr (by positivity))
    rw [prod_range_succ,prod_range_succ,gap_step,mul_add,
      show ∀ a b c d : ℂ, a*c-b*d = (a-b)*c + b*(c-d) from by intros;ring]
    refine (norm_add_le ..).trans ?_
    rw [norm_mul,norm_mul]
    refine add_le_add ?_ (mul_le_mul (hh.trans hb) (hg m (by omega))
      (norm_nonneg _) (ht.trans hb))
    rw [bill_step,mul_right_comm]
    exact mul_le_mul h (hu m (by omega)) (norm_nonneg _) ((norm_nonneg _).trans h)

theorem sum_cap (m : ℕ) : billAt m ≤ Real.exp 4 :=
  Real.exp_le_exp.mpr (sub_le_self _ (by positivity))

end Sprig
end Coarse
end Plaquette
