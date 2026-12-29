module

public import Plaquette.GrowFactor
public import Plaquette.GrowTsum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A uniform exponential envelope for shifted Gaussian winding distributions. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Horizon
open Filter Topology Harmonic Test Height Coarse.Background
open Coarse hiding square
variable {n d m k : ℕ} {u w : Winding} {U V ε a z : ℝ}

open PairLimit Coarse.Choices
variable {K M p α b t L : ℝ} {x y : Site n} {i : Bool}

def ceiling (M : ℝ) := Real.exp (4*M+4)
theorem one_shift (hK : 0 < K) (hM : K ≤ M) (x y : Site n) (w : Winding) (i : Bool) :
    -(Height.drift x y w i ^ 2)/(2*K) ≤ 2*M+2-2*|(w i:ℝ)| := by
  have h₁ := chart_band i x
  have h₂ := chart_band i y
  have hl : |(w i:ℝ)| ≤ |Height.drift x y w i|+1 := by
    rw [abs_le]
    have h := abs_le.mp (le_refl |Height.drift x y w i|)
    unfold Height.drift at *
    constructor <;> linarith [h₁.1,h₁.2,h₂.1,h₂.2]
  rw [div_le_iff₀ (by positivity)]
  nlinarith only [sq_nonneg (|Height.drift x y w i|-2*K),sq_abs (Height.drift x y w i),
    mul_le_mul_of_nonneg_right hl hK.le,mul_le_mul_of_nonneg_right hM hK.le]

theorem envelope (hK : 0 < K) (hM : K ≤ M) (x y : Site n) (w : Winding) :
    wind K x y w ≤ ceiling M * shell (twice w) := by
  rw [wind,ceiling,shell,← Real.exp_add,Real.exp_le_exp,Fintype.sum_bool,size_twice,size,
    neg_add,add_div]
  linarith only [one_shift hK hM x y w true,one_shift hK hM x y w false]

def profile (K : ℝ) (x y : Site n) := pairPart (wind K x y)
theorem marked (K : ℝ) (x y : Site n) (w : Winding) :
    profile K x y (twice w) = wind K x y w := pairPart_twice ..
theorem unmarked (K : ℝ) (x y : Site n) (h : w ∉ Set.range twice) :
    profile K x y w = 0 := by simp [profile,pairPart,h]

theorem positive (K : ℝ) (x y : Site n) (w : Winding) : 0 ≤ profile K x y w := by
  by_cases h : w ∈ Set.range twice
  · obtain ⟨m,rfl⟩ := h
    rw [marked]; exact (wind_pos ..).le
  rw [unmarked _ _ _ h]

theorem cost (hK : 0 < K) (hM : K ≤ M) (x y : Site n) (w : Winding) :
    profile K x y w ≤ ceiling M * shell w := by
  by_cases h : w ∈ Set.range twice
  · obtain ⟨m,rfl⟩ := h
    rw [marked]; exact envelope hK hM ..
  rw [unmarked _ _ _ h]
  exact mul_nonneg (Real.exp_pos _).le (shell_pos _).le

theorem profile_sum (hK : 0 < K) (x y : Site n) : Summable (profile K x y) :=
  Summable.of_nonneg_of_le (positive K x y) (cost hK le_rfl x y)
    ((shell_sum (s:=1) (by norm_num)).mul_left _).summable

end Horizon
end Plaquette
