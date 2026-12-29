module

public import Plaquette.FarVoltage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Lift the actual pair-and-winding Hodge field from the Poisson formula on every remote small label. -/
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

def wireData (x y : Site n) (m : Winding) : Background n :=
  ⟨faultsOf x y,reachFactor,Height.field x y m,Height.offset x y m⟩

theorem wire_compatible (x y : Site n) (m : Winding) :
    (wireData x y m).compatible := by
  unfold compatible
  simp only [wireData,Height.field,Height.free,Height.offset,sub_add_cancel]
  exact whole_real _

theorem wire_tame (ha : remoteAt j x y o) (hm : shortBand n j m) :
    (wireData x y m).Tame j o := by
  have h₁ (z : Site n) (hz : R (z-o) ≤ 300*spanR j) (i : Bool) :
      |Height.field x y m i z| ≤ limit j := by
    rw [field_eq,Pi.add_apply,Pi.add_apply]
    exact (abs_add_le ..).trans (by linarith [small_slope ha hz i,background_const hm x y i z])
  have h₂ (z : Site n) (hz : R (z-o) ≤ 150*spanR j) (i l : Bool) :
      |Height.field x y m i (z-step l) - Height.field x y m i z| ≤ limit j*(lengthR j)⁻¹ := by
    rw [field_eq,Pi.add_apply,Pi.add_apply,Pi.add_apply]
    unfold Height.constant
    rw [add_sub_add_right_eq_sub]
    exact small_change ha hz i l
  constructor
  · intro z hz i
    cases i
    · exact h₁ z hz true
    simp only [turn,wireData,ite_true,abs_neg]
    exact h₁ z hz false
  intro z hz i l
  cases i
  · exact h₂ z hz true l
  simp only [turn,wireData,ite_true,neg_sub_neg]
  rw [abs_sub_comm]
  exact h₂ z hz false l

theorem wire_lift (x y : Site n) (hm : shortBand n j m) (hs : 0 < s)
    (he : 1/10000 ≤ s*(h/2)) : (wireData x y m).CanLift s h j :=
  can_lift (wire_compatible x y m) hs he (fun _ ha => wire_tame ha hm)

theorem shortBand.mono (ha : shortBand n k m) (hj : j ≤ k) : shortBand n j m := by
  intro i
  refine le_trans ?_ (ha i)
  unfold lengthR
  gcongr
  exact span_mono hj

theorem shortBand.field_bound (hm : shortBand n j m) (hr : x=y ∨ 13440000 ≤ R (x-y))
    (i : Bool) (z : Site n) : |Height.field x y m i z| ≤ 33/100 := by
  have hh : 1 ≤ lengthR j := by unfold lengthR; exact_mod_cast (span_pos j)
  exact field_small _ _ _ _ (le_trans (b:=20000*lengthR j*(|(m i:ℝ)|+1))
    (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    ((hm i).trans (by linarith [Flux.side_pos n]))) hr z

theorem wire_clean (x : Site n) (m : Winding) : (wireData x x m).lossZone = 0 := by
  simp [lossZone,wireData,faultsOf]

end Background

end Coarse
end Plaquette
