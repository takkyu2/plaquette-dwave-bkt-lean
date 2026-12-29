module

public import Plaquette.FarPole
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Bounds for the two-pole field valid also with coincident endpoints and arbitrary integer winding. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Coarse
open scoped Classical
open Polymer Test
open Height hiding flat

variable {n j k d : ℕ} {X Y : Label n} {o x y : Site n} {P Q : Packet n}
    {F : Batch n} {i l : Bool} {t : ℝ}

variable {s h b r M N : ℝ} {I : Flow n} {φ ψ : Face n} {U : Test.Z n}
    {T : Tagged n → ℂ}

variable {D : Background n} {G : Batch n} {v : State n} {Y₀ : Label n}

namespace Background
open Matrix

open Harmonic
variable {z : Site n} {m : Winding}

def faultsOf (x y : Site n) : Label n := if x = y then ∅ else {x,y}

def remoteAt (j : ℕ) (x y o : Site n) :=
  ∀ u ∈ faultsOf x y, reachFactor*spanR j < R (o-u)

def shortBand (n j : ℕ) (m : Winding) :=
  ∀ i, 20000*lengthR j*(|(m i:ℝ)|+1) ≤ side n

theorem background_const (hm : shortBand n j m) (x y : Site n) (i : Bool) (z : Site n) :
    |constant n (drift x y m) i z| ≤ limit j/2 := by
  have hr := lengthR_pos j
  have hl := Flux.side_pos n
  rw [constant,abs_div,abs_of_pos hl]
  refine (div_le_div_of_nonneg_right (drift_le i x y m) hl.le).trans ?_
  unfold limit
  field_simp
  linarith [hm i]

variable (ha : remoteAt j x y o)
include ha

theorem small_slope (hz : R (z-o) ≤ 300*spanR j) (i : Bool) :
    |slope (voltage x y) i z| ≤ limit j/2 := by
  rw [Height.slope,Height.voltage,Height.source,mulVec_sub,mulVec_sub,Pi.neg_apply,abs_neg,Pi.sub_apply]
  by_cases h : x = y
  · rw [h,sub_self,abs_zero]; linarith [limit_pos j]
  simp [remoteAt,faultsOf,h] at ha
  exact (abs_sub ..).trans (by
    change |(along n i *ᵥ pole x) z| + |(along n i *ᵥ pole y) z| ≤ _
    linarith [pole_one ha.1 hz i,pole_one ha.2 hz i])

theorem small_change (hz : R (z-o) ≤ 150*spanR j) (i l : Bool) :
    |slope (voltage x y) i (z-step l) - slope (voltage x y) i z| ≤ limit j*(lengthR j)⁻¹ := by
  simp only [Height.slope,Height.voltage,Height.source,mulVec_sub,Pi.neg_apply,Pi.sub_apply]
  by_cases h : x = y
  · simp only [h,sub_self,abs_zero]
    exact mul_nonneg (limit_pos _).le (inv_pos.mpr (lengthR_pos _)).le
  simp [remoteAt,faultsOf,h] at ha
  have hh := abs_sub ((along n i *ᵥ pole y) (z-step l) - (along n i *ᵥ pole y) z)
    ((along n i *ᵥ pole x) (z-step l) - (along n i *ᵥ pole x) z)
  refine le_trans (le_of_eq (congrArg (fun t : ℝ => |t|) ?_))
    (hh.trans (by linarith [pole_two ha.1 hz i l,pole_two ha.2 hz i l]))
  unfold pole
  ring

end Background

end Coarse
end Plaquette
