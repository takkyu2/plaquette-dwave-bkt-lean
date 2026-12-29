module

public import Plaquette.BinSeparate
public import Plaquette.BinWeights
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp

/-! A thermal circle with a fixed finite mesh inside every active block. -/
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

abbrev Tick (N m : ℕ) := Option (Fin N × Fin m)
def slots (m : ℕ) (i : Fin N) : List (Tick N m) :=
  List.ofFn (fun k => some (i,k))
def times (m : ℕ) : Clock N → List (Tick N m)
  | none => [none]
  | some i => slots m i
def film (m : ℕ) (l : List (Clock N)) : List (Tick N m) := l.flatMap (times m)
def circle (N m : ℕ) := film m (reel N)

def durationAt (β δ : ℝ) : Tick N m → ℝ
  | none => width (N:=N) (β/Mol.Optic.unit m δ) none * Mol.Optic.unit m δ
  | some _ => δ
def run (H : Sq κ) (β δ : ℝ) (z : Tick N m) := (-durationAt β δ z) • H

theorem duration_nn (hm : Mol.Optic.Mesh m δ) (ht : 80*N ≤ β/Mol.Optic.unit m δ)
    (z : Tick N m) : 0 ≤ durationAt β δ z := by
  cases z
  · exact mul_nonneg (width_pos ht none) hm.upos.le
  exact hm.fine.le

theorem film_add (m : ℕ) (u v : List (Clock N)) :
    film m (u ++ v) = film m u ++ film m v := by simp [film]
theorem film_some (m : ℕ) (i : Fin N) (v : List (Clock N)) :
    film m (some i :: v) = slots m i ++ film m v := by simp [film,times]

theorem duration_film (m : ℕ) (β δ : ℝ) (l : List (Clock N)) :
    ((film m l).map (durationAt β δ)).sum =
      duration (β/Mol.Optic.unit m δ) l * Mol.Optic.unit m δ := by
  induction l with
  | nil => simp [film,duration]
  | cons u l ih =>
    have hh : ((times m u).map (durationAt β δ)).sum =
        width (β/Mol.Optic.unit m δ) u * Mol.Optic.unit m δ := by
      cases u with
      | none => simp [times,durationAt]
      | some i =>
        rw [times,slots,List.map_ofFn,List.sum_ofFn]
        change (∑ _ : Fin m, δ) = 80 * Mol.Optic.unit m δ
        rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
        exact length_eq m δ
    rw [show film m (u::l) = times m u ++ film m l from rfl,List.map_append,List.sum_append,hh,ih]
    simp only [duration,List.map_cons,List.sum_cons,add_mul]

theorem total_duration (N : ℕ) (β : ℝ) (hm : Mol.Optic.Mesh m δ) :
    ((circle N m).map (durationAt β δ)).sum = β := by
  rw [circle,duration_film,duration,time_span,div_mul_cancel₀ _ hm.upos.ne']

theorem bare_run (H : Sq κ) (β δ : ℝ) (l : List (Tick N m)) :
    bareProduct (run H β δ) l = heat H (l.map (durationAt β δ)).sum := by
  induction l with
  | nil => simp [bareProduct,heat_zero]
  | cons u l ih => rw [bareProduct,List.map_cons,List.sum_cons,heat_add,ih]; rfl

theorem bare_film (H : Sq κ) (β δ : ℝ) (m : ℕ) (l : List (Clock N)) :
    bareProduct (run H β δ) (film m l) =
      heat (Mol.Optic.unit m δ • H) (duration (β/Mol.Optic.unit m δ) l) := by
  rw [bare_run,duration_film,heat,heat,smul_smul,neg_mul]

theorem blank [Nonempty κ] (H : Sq κ) (N : ℕ) (β : ℝ) (hm : Mol.Optic.Mesh m δ) :
    Slice.blank (run H β δ) (circle N m) = partition H β := by
  rw [blank_eq,bare_run,total_duration N β hm,partition]

end Bins
end Surface
end Plaquette
