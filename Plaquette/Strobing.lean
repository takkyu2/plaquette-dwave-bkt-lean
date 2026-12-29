module

public import Plaquette.Unmarked
public import Plaquette.HeatChange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity

/-! A product limit with exact unmarked evolution between successive opportunities for an odd insertion. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Surface
open Tensor Mirror
open scoped Kronecker Matrix.Norms.Operator
open NormedSpace Filter Topology


variable {κ ι : Type} [Fintype κ] [DecidableEq κ] [DecidableEq ι] [Fintype ι]

variable {α : Type} [Nonempty κ]


variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [Nontrivial X]

def strobe (A B : X →L[ℝ] X) (r : ℝ) :=
  (1 + r • B) * exp (r • A)

theorem strobe_limit (A B : X →L[ℝ] X) (x : X) :
    Tendsto (fun n => (strobe A B (dt n)^n) x) atTop (𝓝 (integrate (A+B) x)) := by
  let +nondep : NormedAlgebra ℚ (X →L[ℝ] X) := .restrictScalars ℚ ℝ _
  have hf : HasDerivAt (fun r : ℝ => 1 + r • B) B 0 := by
    simpa only [one_smul] using! (((hasDerivAt_id' (0:ℝ)).smul_const B).const_add (1:X →L[ℝ] X))
  have hh : HasDerivAt (strobe A B) (A+B) 0 := by
    unfold strobe
    simpa [add_comm] using! hf.fun_mul (hasDerivAt_exp_smul_const A 0)
  exact (product_limit hh (by simp [strobe])).eval_const x

def snapStep (H : Sq κ) (o : ι → ℕ) (F : ι → Sq κ) :=
  strobe (driving H o 0) (driving 0 o F)

omit [Nonempty κ] in
theorem drive_sum (H : Sq κ) (o : ι → ℕ) (F : ι → Sq κ) :
    driving H o 0 + driving 0 o F = driving H o F := by
  apply ContinuousLinearMap.ext
  intro Y
  change driving H o 0 Y + driving 0 o F Y = _
  funext s
  simp [drive]

omit [Nonempty κ] in
theorem drive_scale (H : Sq κ) (o : ι → ℕ) (r : ℝ) :
    r • driving H o 0 = driving (r • H) o 0 := by
  apply ContinuousLinearMap.ext
  intro Y
  change r • driving H o 0 Y = _
  funext s
  simp [drive]

theorem snap_limit (H : Sq κ) (o : ι → ℕ) (F : ι → Sq κ) (Y : Table κ ι) :
    Tendsto (fun n => (snapStep H o F (dt n)^n) Y)
      atTop (𝓝 (integrate (driving H o F) Y)) := by
  have he := strobe_limit (driving H o 0) (driving 0 o F) Y
  rw [← drive_sum H o F]
  exact he

theorem snap_eq (H : Sq κ) (o : ι → ℕ) (F : ι → Sq κ) (r : ℝ)
    (Y : Table κ ι) (s : Fock ι) :
    snapStep H o F r Y s = exp (r • H) * Y s +
      r • ∑ i ∈ s, signAt o i s • (F i * (exp (r • H) * Y (s.erase i))) := by
  let Z := integrate (r • driving H o 0) Y
  have he (t : Fock ι) : Z t = exp (r • H) * Y t := by
    unfold Z; rw [drive_scale]; apply free_flow; simp
  change Z s + r • driving (0:Sq κ) o F Z s = _
  simp only [drive,he,zero_mul,zero_add]

end Surface
end Plaquette
