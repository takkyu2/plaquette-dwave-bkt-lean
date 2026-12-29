module

public import Plaquette.CutSend
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp

/-! Equivalent orderings of the time-, site- and eigenmode sums in the unnormalized quadratic form. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open scoped Plaquette.Seven Matrix.Norms.L2Operator
open Matrix Tensor Plaquette.Lattice
open Mol.Cellar

namespace Dimer
open Crystal Mirror
open Crystal (step)
set_option synthInstance.maxSize 4096
variable {κ : Type} [Fintype κ] [DecidableEq κ] {n d : ℕ}


namespace Fold
open Surface
open Crystal (step)
open scoped Kronecker
variable {ι : Type} [Fintype ι] [DecidableEq ι]

open Surface.Bins Mol.Optic Time
variable {N m : ℕ} {β δ g : ℝ} {I J : Type}


theorem sum_cross {X Y : Type} [Fintype X] [Fintype Y] (F : X × Y → X × Y → ℝ) :
    (∑ i, ∑ j, F i j) = ∑ x, ∑ y, ∑ u, ∑ v, F (x,u) (y,v) := by
  simp only [Fintype.sum_prod_type]
  exact sum_congr rfl fun _ _ => sum_comm

theorem sum_labels [Fintype I] (F : Label I N m → Label I N m → ℝ) :
    (∑ i, ∑ j, F i j) = ∑ x, ∑ y, ∑ u, ∑ v, ∑ p, ∑ q, F (x,u,p) (y,v,q) := by
  rw [sum_cross]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_cross _

def measure (l : Levels) (H : Op (Sites n d)) (β δ : ℝ) (N m : ℕ) (w : Grid n d → ℝ) :=
  ∑ i : Label (Grid n d) N m, ∑ j : Label (Grid n d) N m, pencil l δ w i * pencil l δ w j *
    quartet (run H β δ) (circle N m) (ink l δ stage i) (ink l δ stage j)

theorem measure_eq (S : Solid n) (hd : 0 < d) (H : Op (Sites n d)) (β δ : ℝ) (N m : ℕ)
    (w : Grid n d → ℝ) :
    measure S.l H β δ N m w / Time.partition H β =
      Time.formOf (Light.full ((S.data hd).readings H β δ m N)) w := by
  rw [measure,sum_labels]
  simp only [Time.formOf,Light.full,timeMean,ArrayData.readings,Bins.reading,
    pencil,ink,lamp_stage S hd,show (S.data hd).l = S.l from rfl,
    Finset.sum_div,Finset.mul_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun u _ =>
    sum_congr rfl fun v _ => sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  ring

end Fold


end Dimer
end Mol
end Plaquette
