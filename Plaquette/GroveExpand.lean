module

public import Plaquette.GroveWeights
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Separating one factor in the finite source polynomial. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Surface
open Matrix Tensor Mirror Filter Topology
open scoped Kronecker Matrix.Norms.Operator
namespace Grove
set_option synthInstance.maxSize 4096

variable {I : Type} [Fintype I] [DecidableEq I]

def atom (i : I) (c : ℂ) (j : I) : ℂ := if j = i then c else 0

omit [Fintype I] in
theorem mon_avoid {s : Fock I} {i : I} (hi : i ∉ s) (w : I → ℂ) (c : ℂ) :
    mon (w + atom i c) s = mon w s := by
  exact prod_congr rfl fun j hj => by simp [atom,show j ≠ i by rintro rfl; contradiction]

omit [Fintype I] in
theorem mon_add (w : I → ℂ) (i : I) (c : ℂ) (s : Fock I) :
    mon (w + atom i c) s = mon w s + if i ∈ s then c * mon w (s.erase i) else 0 := by
  by_cases hi : i ∈ s
  · rw [ite_eq_left hi,mon,mon,← mul_prod_erase _ _ hi,← mul_prod_erase _ w hi,
      Pi.add_apply,show atom i c i = c by simp [atom],add_mul]
    have he := mon_avoid (notMem_erase i s) w c
    rw [mon,mon] at he
    rw [he]
    rfl
  rw [ite_eq_right hi,add_zero,mon_avoid hi]

theorem sum_insert {R : Type} [AddCommMonoid R] (i : I) (f : Fock I → R) :
    ∑ s : Fock I, (if i ∈ s then f (s.erase i) else 0) =
      ∑ t : Fock I, if i ∈ t then 0 else f t := by
  have he (t : Fock I) : (if i ∈ t then 0 else f t) = if i ∉ t then f t else 0 := by
    by_cases h : i ∈ t <;> simp [h]
  simp_rw [he]
  rw [← sum_filter,← sum_filter]
  refine Finset.sum_bij' (fun s _ => s.erase i) (fun t _ => insert i t) ?_ ?_ ?_ ?_ ?_
  · intro s _; simp
  · intro t _; simp
  · intro s hs; exact insert_erase (Finset.mem_filter.mp hs).2
  · intro t ht; exact erase_insert (Finset.mem_filter.mp ht).2
  intro s _; rfl

end Grove
end Surface
end Plaquette
