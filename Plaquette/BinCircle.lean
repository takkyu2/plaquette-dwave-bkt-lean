module

public import Plaquette.BinTag
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp

/-! The clock sums for the contact estimate and for the orthogonal surface modes. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Surface
open Matrix Tensor Mirror
open scoped Kronecker Matrix.Norms.Operator
open Plaquette.Lattice Plaquette.Lattice.Time Mol.Optic
open NormedSpace Filter Topology
set_option synthInstance.maxSize 4096
variable {κ : Type} [Fintype κ] [DecidableEq κ]

namespace Bins
variable {N m : ℕ} {β δ : ℝ}

theorem film_sum {R : Type} [AddCommMonoid R] (f : Tick N m → R) (l : List (Clock N)) :
    ((film m l).map f).sum = (l.map fun u => ((times m u).map f).sum).sum := by
  induction l with
  | nil => simp [film]
  | cons u l ih =>
    rw [show film m (u::l) = times m u ++ film m l from rfl,List.map_append,List.sum_append,ih,
      List.map_cons,List.sum_cons]

theorem circle_sum {R : Type} [AddCommMonoid R] (f : Tick N m → R) :
    ((circle N m).map f).sum = f none + ∑ i, ∑ j, f (some (i,j)) := by
  rw [circle,film_sum,reel,List.map_cons,List.sum_cons,List.map_ofFn,List.sum_ofFn]
  simp only [Function.comp_apply,times,slots,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    add_zero,List.map_ofFn,List.sum_ofFn]

theorem mark_sum (u : Fin N) (w : Fin m → ℝ) :
    ((circle N m).map (mark u w)).sum = ∑ j, w j := by
  rw [circle_sum]
  simp only [mark,zero_add]
  rw [sum_comm]
  simp

theorem mark_product (u v : Fin N) (w s : Fin m → ℝ) :
    ((circle N m).map (fun z => mark u w z * mark v s z)).sum =
      if u = v then ∑ j, w j * s j else 0 := by
  rw [circle_sum]
  simp only [mark,zero_mul,zero_add]
  rw [sum_comm]
  by_cases h : u=v
  · subst v;simp
  simp [h,Ne.symm h,ite_mul,mul_ite]

end Bins
end Surface
end Plaquette
