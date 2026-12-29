module

public import Plaquette.GleamBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module

/-! Separate the chosen axis while leaving all other hopping terms unchanged. -/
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

variable (B : Sq ι) (A : Fin n → Grid n d → Sq ι)
def base (i : Fin n) := B + ∑ j ∈ univ.erase i, ∑ x, (A j x + (A j x)ᵀ)
def untwisted := B + ∑ j, ∑ x, (A j x + (A j x)ᵀ)
def driven (i : Fin n) (b : Cycle d) (t : ℝ) :=
  liftR B + ∑ j, ∑ x, pair (A j x) (thread i b j x) t

omit [Fintype ι] [DecidableEq ι] [Nonempty ι] in
theorem all_terms (i : Fin n) :
    total (base B A i) (∑ x, A i x) = untwisted B A := by
  rw [total,base,transpose_sum,← sum_add_distrib,add_assoc,sum_erase_add _ _ (mem_univ _)]
  rfl

omit [Fintype ι] [DecidableEq ι] [Nonempty ι] in
theorem other (h : j ≠ i) (b : Cycle d) (x : Grid n d) (t : ℝ) :
    pair (A j x) (thread i b j x) t = liftR (A j x + (A j x)ᵀ) := by
  simp [thread,h,pair,phase_zero,liftR_add]

omit [Fintype ι] [DecidableEq ι] [Nonempty ι] in
theorem split (i : Fin n) (b : Cycle d) (t : ℝ) :
    driven B A i b t = liftR (base B A i) + ∑ x, pair (A i x) (thread i b i x) t := by
  rw [driven,← sum_erase_add _ _ (mem_univ i),base,liftR_add,liftR_sum,add_assoc]
  congr 2
  apply sum_congr rfl
  intro j hj
  rw [liftR_sum]
  exact sum_congr rfl fun x _ => other A (mem_erase.mp hj).1 b x t

variable {B A} {v : ι → ℝ}
theorem control (hn : 2 ≤ n) (hb : 0 < β) (h : Shift v B 0)
    (ha : ∀ j x, Shift v (A j x) (ramp i b (Crystal.step j x)-ramp i b x))
    (hh : (untwisted B A).IsSymm)
    (hm : ∀ x, Gibbs.avg (β • untwisted B A) (A i x + (A i x)ᵀ) ≤ 4*10^9*g^2) :
    Mirror.response β (fun t => (exp (β • driven B A i b t)).trace) ≤
      10^9*g^2*length d^(n-2) := by
  have he : Shift v (base B A i) 0 := by
    refine h.add (Shift.sum fun j hj => Shift.sum fun x _ => ?_)
    have hx := ha j x
    rw [idle_step (mem_erase.mp hj).1] at hx
    exact hx.add (by simpa only [neg_zero] using hx.transpose)
  simp only [split B A i b]
  exact response_bound hn hb he (ha i) (by rw [all_terms]; exact hh)
    (by rw [all_terms]; exact hm)

end Gleam
end Plaquette
