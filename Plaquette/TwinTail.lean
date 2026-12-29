module

public import Plaquette.TwinCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Exponential tails of the two-component electronic winding, also for the two-source trace with arbitrary plaquette insertions. -/
@[expose] public section
noncomputable section
open Finset Filter Topology
namespace Plaquette
namespace Harmonic



open Matrix NormedSpace Flux
set_option synthInstance.maxSize 4096

def drift (m : Winding) : Angles := fun i => if 0 ≤ (m i:ℝ) then 2 else -2

def size (m : Winding) := |(m false:ℝ)| + |(m true:ℝ)|
theorem size_nn (m : Winding) : 0 ≤ size m := by unfold size; positivity

theorem drift_value (m : Winding) : (phase m (drift m)).re = 2 * size m := by
  have h (i : Bool) : (drift m i * (m i:ℂ)).re = 2 * |(m i:ℝ)| := by
    unfold drift
    split
    · rw [abs_of_nonneg (by assumption)]; simp
    · rw [abs_of_neg (lt_of_not_ge (by assumption))]; simp
  rw [phase,Fintype.sum_bool,Complex.add_re,h,h,size]
  ring

theorem drift_im (m : Winding) (x : AnglesR) (i : Bool) :
    |(angles (drift m + irot x) i).im| ≤ 4 := by
  simp only [angles,Pi.add_apply,drift,irot]
  split <;> norm_num [Complex.mul_im]

theorem chart_bounds {n : ℕ} (x : Site n) (i : Bool) :
    0 ≤ chart i x ∧ chart i x ≤ 1 := by
  have := side_pos n
  unfold chart
  refine ⟨by positivity, (div_le_iff₀ this).mpr ?_⟩
  rw [one_mul]
  exact_mod_cast (ZMod.val_lt (coord i x)).le

variable {n : ℕ} {P I E : Type} [Fintype P] [DecidableEq P] [Fintype I] [Fintype E]
  (c : Cell P I E) (k : Option ℕ) (β : ℝ)

def joint (B : RealOp P n k) (j : Winding) := record c k β B j / Z k (H c n) β

def emptyW (n : ℕ) := joint c k β (1:RealOp P n k)
def pairW (u w : Fin 4 → P) (x y : Site n) := joint c k β (block k (observable u w x y))

theorem joint_bound (hk : valid (Mode n P) k) (hβ : 0 ≤ β)
    {B : RealOp P n k} (hB : Bound B 1) {p : AnglesR}
    (hp : placed c k β B p) (hp' : ∀ i, |p i| ≤ 2) (j : Winding) :
    |joint c k β B j| ≤ grant (bare c β) * Real.exp (-2*size j) := by
  have hz := Z_pos c hk β
  have he := (projected c k β hk B).estimate (drift j) j
    (fun x => trace_bound c k β hk hβ hB hp hp' _ (drift_im j x))
  rw [drift_value,Complex.norm_real,Real.norm_eq_abs] at he
  rw [joint,abs_div,abs_of_pos hz,div_le_iff₀ hz,neg_mul,Real.exp_neg,← div_eq_mul_inv,
    div_mul_eq_mul_div,le_div_iff₀ (Real.exp_pos _),mul_comm]
  exact he

theorem empty_tail (hk : valid (Mode n P) k) (hβ : 0 ≤ β) (j : Winding) :
    |emptyW c k β n j| ≤ grant (bare c β) * Real.exp (-2*size j) :=
  joint_bound c k β hk hβ Bound.one (placed_one c k β hk) (by simp) j

theorem pair_tail (hk : valid (Mode n P) k) (hβ : 0 ≤ β)
    (u w : Fin 4 → P) (x y : Site n) (j : Winding) :
    |pairW c k β u w x y j| ≤ grant (bare c β) * Real.exp (-2*size j) := by
  have hI := (observable_bound u w x y).restrict (e := (Subtype.val : Sector (Mode n P) k → _))
    Subtype.val_injective
  refine joint_bound c k β hk hβ hI (placed_pair c k β hk u w x y) (fun i => ?_) j
  obtain ⟨h₁,h₂⟩ := chart_bounds x i
  obtain ⟨h₃,h₄⟩ := chart_bounds y i
  rw [abs_le]; constructor <;> linarith

end Harmonic
end Plaquette
