module

public import Plaquette.GleamRamp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module

/-! Gauge equivalence of seam and uniform hopping phases in the full Gibbs trace. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Gleam
open Matrix Tensor Mirror NormedSpace Filter Topology
open scoped Matrix.Norms.Operator
set_option synthInstance.maxSize 4096
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {g β a t C : ℝ} {K J : Sq ι}

open Crystal
open Crystal.Flow (length length_pos)
variable {n d : ℕ} {i j : Fin n} {b : Cycle d}

variable {v : ι → ℝ} {A : Grid n d → Sq ι}

omit [Fintype ι] [DecidableEq ι] [Nonempty ι] in
theorem gauge (h : Shift v J a) (t s : ℝ) :
    chg v ((t:ℂ)*Complex.I) (pair J s t) = pair J (a+s) t := by
  have hz (p : ℝ) : Complex.exp ((t:ℂ) * Complex.I * ↑p) = phase p t := by
    unfold phase
    rw [Complex.ofReal_mul]; congr 1; ring
  rw [pair,pair,chg_add,chg_smul,chg_smul,h.chg_eq,h.transpose.chg_eq,hz,hz,
    smul_smul,smul_smul,phase_mul,phase_mul,add_comm a s,neg_add]

omit [Fintype ι] [DecidableEq ι] [Nonempty ι] in
theorem collect {X : Type} [Fintype X] (T : X → Sq ι) (a t : ℝ) :
    ∑ x, pair (T x) a t = pair (∑ x, T x) a t := by
  simp only [pair,transpose_sum,liftR_sum,Finset.smul_sum,sum_add_distrib]

def sumZ (K : Sq ι) (A : Grid n d → Sq ι) (i : Fin n) (b : Cycle d) (β t : ℝ) :=
  (exp (β • (liftR K + ∑ x, pair (A x) (thread i b i x) t))).trace

omit [Nonempty ι] in
theorem spread (h : Shift v K 0) (ha : ∀ x, Shift v (A x) (ramp i b (Crystal.step i x)-ramp i b x))
    (β : ℝ) : sumZ K A i b β = circular K (∑ x, A x) (speed d) β := by
  funext t
  let z := (t:ℂ)*Complex.I
  have he (x : Grid n d) :
      chg v z (pair (A x) (thread i b i x) t) = pair (A x) (speed d) t := by
    unfold z
    rw [gauge (ha x),single_step]
  rw [sumZ,← chg_trace v z,chg_exp,← Complex.coe_smul,chg_smul,Complex.coe_smul,
      chg_add,h.chg_eq,Complex.ofReal_zero,mul_zero,Complex.exp_zero,one_smul,chg_sum]
  simp only [he,collect,circular]

end Gleam
end Plaquette
