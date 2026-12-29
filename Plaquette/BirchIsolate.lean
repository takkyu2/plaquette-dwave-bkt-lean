module

public import Plaquette.BirchGap
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The normalized heat operator converges to the rank-one spectral projection. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
open Matrix Tensor Filter Topology
open scoped ContDiff
namespace Birch
set_option synthInstance.maxSize 4096

variable {ι : Type} [Fintype ι] {B C D : Sq ι} {x : ι → ℝ} {e : ℝ}

open NormedSpace
open scoped Matrix.Norms.Operator
variable [DecidableEq ι]

open Lattice.Time

theorem Top.projector (h : Top B x e) :
    Tendsto (fun s => heat (center B e) s) atTop (𝓝 (point x)) := by
  let hs := h.center_symm
  let r (i : ι) : ℝ := if Tensor.level hs i = 0 then 1 else 0
  have hp (i : ι) := h.level (mode_norm hs i) (mode_eigen hs i)
  have hu (i : ι) : point x *ᵥ mode hs i = r i • mode hs i := by
    rcases hp i with hi|hi
    · simp [r,hi.1,hi.2]
    simp [r,hi.1.ne',hi.2]
  have hq : point x * Q hs = Q hs * diagonal r := by
    ext i j
    rw [mul_diagonal,Matrix.mul_apply',mul_comm]
    exact congrFun (hu j) i
  have hn : inverse hs (diagonal r) = point x := by
    rw [inverse,act,← hq,mul_assoc,unitR,mul_one]
  let d (s : ℝ) (i : ι) := Real.exp (-s * Tensor.level hs i)
  have hl : Tendsto d atTop (𝓝 r) := by
    apply tendsto_pi_nhds.mpr
    intro i
    rcases hp i with hi|hi
    · simp [d,r,hi.1]
    unfold d r
    simp only [ite_eq_right hi.1.ne',neg_mul,← mul_neg]
    exact Real.tendsto_exp_atBot.comp (tendsto_id.atTop_mul_const_of_neg (neg_neg_of_pos hi.1))
  have hc : Continuous (fun w => inverse hs (diagonal w)) := by
    unfold inverse act
    fun_prop
  have ht := hc.continuousAt.tendsto.comp hl
  change Tendsto (fun s => inverse hs (diagonal (d s))) atTop (𝓝 (inverse hs (diagonal r))) at ht
  simp only [d,← fourier_heat,inverse_fourier,hn] at ht
  exact ht

end Birch
end Plaquette
