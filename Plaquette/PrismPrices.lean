module

public import Plaquette.PrismScalar
public import Plaquette.PrismAccuracy
public import Plaquette.PrismTotal00
public import Plaquette.PrismTotal01
public import Plaquette.PrismTotal02
public import Plaquette.PrismTotal10
public import Plaquette.PrismTotal11
public import Plaquette.PrismTotal12
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! Exact integer sums from the six shifted columns and their rational enclosures. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Seven
open Tensor Matrix
namespace Prism

def mate (m : Mark) : Mark := if m.2 = 2 then (m.1,0) else m
set_option maxHeartbeats 1500000 in
theorem rounded (m : Mark) (i : Fin 5) (h : m.2 ≠ 2 ∨ i ≠ 4) :
    |observation Data.pair m (mate m) i - approx m.1 m.2 i| ≤ 0.0005 := by
  rcases m with ⟨b,k⟩
  rw [obs_eq]
  cases b <;> fin_cases k <;> fin_cases i
  · change |((∑ s, product Data.pair (false,0) (false,0) 0 s : ℤ) : ℝ) / denom 0 / 2 -
        approx false 0 0| ≤ _
    rw [Data.sum000]
    norm_num [denom,approx]
  · change |((∑ s, product Data.pair (false,0) (false,0) 1 s : ℤ) : ℝ) / denom 1 / 2 -
        approx false 0 1| ≤ _
    rw [Data.sum001]
    norm_num [denom,approx]
  · change |((∑ s, product Data.pair (false,0) (false,0) 2 s : ℤ) : ℝ) / denom 2 / 2 -
        approx false 0 2| ≤ _
    rw [Data.sum002]
    norm_num [denom,approx]
  · change |((∑ s, product Data.pair (false,0) (false,0) 3 s : ℤ) : ℝ) / denom 3 / 2 -
        approx false 0 3| ≤ _
    rw [Data.sum003]
    norm_num [denom,approx]
  · change |((∑ s, product Data.pair (false,0) (false,0) 4 s : ℤ) : ℝ) / denom 4 / 2 -
        approx false 0 4| ≤ _
    rw [Data.sum004]
    norm_num [denom,approx]
  · change |((∑ s, product Data.pair (false,1) (false,1) 0 s : ℤ) : ℝ) / denom 0 / 2 -
        approx false 1 0| ≤ _
    rw [Data.sum010]
    norm_num [denom,approx]
  · change |((∑ s, product Data.pair (false,1) (false,1) 1 s : ℤ) : ℝ) / denom 1 / 2 -
        approx false 1 1| ≤ _
    rw [Data.sum011]
    norm_num [denom,approx]
  · change |((∑ s, product Data.pair (false,1) (false,1) 2 s : ℤ) : ℝ) / denom 2 / 2 -
        approx false 1 2| ≤ _
    rw [Data.sum012]
    norm_num [denom,approx]
  · change |((∑ s, product Data.pair (false,1) (false,1) 3 s : ℤ) : ℝ) / denom 3 / 2 -
        approx false 1 3| ≤ _
    rw [Data.sum013]
    norm_num [denom,approx]
  · change |((∑ s, product Data.pair (false,1) (false,1) 4 s : ℤ) : ℝ) / denom 4 / 2 -
        approx false 1 4| ≤ _
    rw [Data.sum014]
    norm_num [denom,approx]
  · change |((∑ s, product Data.pair (false,2) (false,0) 0 s : ℤ) : ℝ) / denom 0 / 2 -
        approx false 2 0| ≤ _
    rw [Data.sum020]
    norm_num [denom,approx]
  · change |((∑ s, product Data.pair (false,2) (false,0) 1 s : ℤ) : ℝ) / denom 1 / 2 -
        approx false 2 1| ≤ _
    rw [Data.sum021]
    norm_num [denom,approx]
  · change |((∑ s, product Data.pair (false,2) (false,0) 2 s : ℤ) : ℝ) / denom 2 / 2 -
        approx false 2 2| ≤ _
    rw [Data.sum022]
    norm_num [denom,approx]
  · change |((∑ s, product Data.pair (false,2) (false,0) 3 s : ℤ) : ℝ) / denom 3 / 2 -
        approx false 2 3| ≤ _
    rw [Data.sum023]
    norm_num [denom,approx]
  · exact (h.elim (fun g => g rfl) (fun g => g rfl)).elim
  · change |((∑ s, product Data.pair (true,0) (true,0) 0 s : ℤ) : ℝ) / denom 0 / 2 -
        approx true 0 0| ≤ _
    rw [Data.sum100]
    norm_num [denom,approx]
  · change |((∑ s, product Data.pair (true,0) (true,0) 1 s : ℤ) : ℝ) / denom 1 / 2 -
        approx true 0 1| ≤ _
    rw [Data.sum101]
    norm_num [denom,approx]
  · change |((∑ s, product Data.pair (true,0) (true,0) 2 s : ℤ) : ℝ) / denom 2 / 2 -
        approx true 0 2| ≤ _
    rw [Data.sum102]
    norm_num [denom,approx]
  · change |((∑ s, product Data.pair (true,0) (true,0) 3 s : ℤ) : ℝ) / denom 3 / 2 -
        approx true 0 3| ≤ _
    rw [Data.sum103]
    norm_num [denom,approx]
  · change |((∑ s, product Data.pair (true,0) (true,0) 4 s : ℤ) : ℝ) / denom 4 / 2 -
        approx true 0 4| ≤ _
    rw [Data.sum104]
    norm_num [denom,approx]
  · change |((∑ s, product Data.pair (true,1) (true,1) 0 s : ℤ) : ℝ) / denom 0 / 2 -
        approx true 1 0| ≤ _
    rw [Data.sum110]
    norm_num [denom,approx]
  · change |((∑ s, product Data.pair (true,1) (true,1) 1 s : ℤ) : ℝ) / denom 1 / 2 -
        approx true 1 1| ≤ _
    rw [Data.sum111]
    norm_num [denom,approx]
  · change |((∑ s, product Data.pair (true,1) (true,1) 2 s : ℤ) : ℝ) / denom 2 / 2 -
        approx true 1 2| ≤ _
    rw [Data.sum112]
    norm_num [denom,approx]
  · change |((∑ s, product Data.pair (true,1) (true,1) 3 s : ℤ) : ℝ) / denom 3 / 2 -
        approx true 1 3| ≤ _
    rw [Data.sum113]
    norm_num [denom,approx]
  · change |((∑ s, product Data.pair (true,1) (true,1) 4 s : ℤ) : ℝ) / denom 4 / 2 -
        approx true 1 4| ≤ _
    rw [Data.sum114]
    norm_num [denom,approx]
  · change |((∑ s, product Data.pair (true,2) (true,0) 0 s : ℤ) : ℝ) / denom 0 / 2 -
        approx true 2 0| ≤ _
    rw [Data.sum120]
    norm_num [denom,approx]
  · change |((∑ s, product Data.pair (true,2) (true,0) 1 s : ℤ) : ℝ) / denom 1 / 2 -
        approx true 2 1| ≤ _
    rw [Data.sum121]
    norm_num [denom,approx]
  · change |((∑ s, product Data.pair (true,2) (true,0) 2 s : ℤ) : ℝ) / denom 2 / 2 -
        approx true 2 2| ≤ _
    rw [Data.sum122]
    norm_num [denom,approx]
  · change |((∑ s, product Data.pair (true,2) (true,0) 3 s : ℤ) : ℝ) / denom 3 / 2 -
        approx true 2 3| ≤ _
    rw [Data.sum123]
    norm_num [denom,approx]
  · exact (h.elim (fun g => g rfl) (fun g => g rfl)).elim

variable {U d μ t α E : ℝ} {x y : Vec} (p : Region U d μ t α)
    (u : Verified (h U d μ t α) x y E) (m : Mark)

include p
theorem enclosing (i : Fin 5) (a : m.2 ≠ 2 ∨ i ≠ 4) :
    |measure (clean_of u) x y m (mate m) i - approx m.1 m.2 i| ≤ 0.0025 := by
  have h := accuracy p u m (mate m) i
  have z := rounded m i a
  exact abs_le.mpr (by constructor <;> linarith only [(abs_le.mp h).1,(abs_le.mp h).2,
    (abs_le.mp z).1,(abs_le.mp z).2])

end Prism

end Seven
end Plaquette
