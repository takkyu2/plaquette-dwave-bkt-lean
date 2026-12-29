module

public import Plaquette.GleamSum
public import Plaquette.LineLoss
public import Plaquette.ArrayHam
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module

/-! Spread a pair twist across all layers in the chosen direction. -/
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

def speed (d : ℕ) := 1 / (2 * length d)
def ramp (i : Fin n) (b : Cycle d) (x : Grid n d) := ((x i - b).val:ℝ)*speed d

theorem wrap (z : Cycle d) :
    ((z+1).val : ℝ) = z.val + 1 - if z+1 = 0 then length d else 0 := by
  have hv := z.val_lt
  have he : (z+1).val = if z.val + 1 = 2*(d+1) then 0 else z.val+1 := by
    rw [ZMod.val_add,ZMod.val_one'' (by omega : 2*(d+1) ≠ 1)]
    split
    · next h => rw [h,Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)
  have hz : z+1 = 0 ↔ (z+1).val = 0 := by simp
  simp only [hz,he]
  split
  · next h =>
    simp only [ite_true,Nat.cast_zero]
    have hh : (z.val:ℝ)+1 = 2*((d:ℝ)+1) := by exact_mod_cast h
    rw [length,hh,sub_self]
  · simp

theorem single_step (i : Fin n) (b : Cycle d) (x : Grid n d) :
    ramp i b (Crystal.step i x) - ramp i b x + thread i b i x = speed d := by
  simp only [ramp,Crystal.step,ite_true,thread,true_and]
  rw [show x i + 1 - b = (x i - b)+1 by abel,wrap]
  simp only [show x i - b + 1 = 0 ↔ x i + 1 = b by rw [show x i-b+1=x i+1-b by abel,sub_eq_zero]]
  split
  · have hl := length_pos d
    unfold speed
    field_simp
    ring
  · ring

theorem idle_step (h : j ≠ i) (b : Cycle d) (x : Grid n d) :
    ramp i b (Crystal.step j x) - ramp i b x = 0 := by
  simp [ramp,Crystal.step,Ne.symm h]

end Gleam
end Plaquette
