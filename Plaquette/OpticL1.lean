module

public import Plaquette.OpticTriangleAbs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! A sharp enough absolute bound for the uniform source, independent of the mesh. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Mol
open Matrix Tensor Plaquette.Lattice
open scoped Plaquette.Seven Matrix.Norms.L2Operator
namespace Optic
open Real Seven.Prism
set_option synthInstance.maxSize 4096
variable {m : ℕ} {δ : ℝ}

theorem kernel_abs (l : Levels) (m : ℕ) (δ : ℝ) :
    δ * (∑ i, ∑ j, |kernel l m δ i j|) / m =
      2*triangle m δ (fun t => |shape l t|) := by
  have he (i j : Fin m) : |kernel l m δ i j| =
      |lower l δ i j| + |lower l δ j i| := by
    rcases lt_trichotomy i j with h|h|h
    · simp [kernel,lower,h,not_lt.mpr h.le]
    · simp [kernel,lower,h]
    simp [kernel,lower,h,not_lt.mpr h.le]
  have ht : ∑ j : Fin m, ∑ i : Fin m, |lower l δ i j| =
      Surface.sumsOver m (fun j i => |shape l (δ*((j:ℝ)-i))|) := by
    rw [← triangle_sum_fin]
    simp only [lower,sep,apply_ite abs,abs_zero]
  simp only [he,sum_add_distrib,ht]
  rw [sum_comm (f:=fun i j => |lower l δ i j|),ht,triangle]
  ring

theorem Mesh.l1 (h : Mesh m δ) (l : Levels) :
    ∑ i, ∑ j, |kernel l m δ i j| ≤ 25 * total l m δ := by
  have ht := (h.interval l).1
  unfold strength at ht
  have he := kernel_abs l m δ
  apply le_of_mul_le_mul_left _ h.fine
  apply (div_le_div_iff_of_pos_right h.mpos).mp
  rw [he]
  rw [show δ * (25 * total l m δ) / m = 25 * (δ * total l m δ / m) by ring]
  linarith only [ht,triangle_abs l h]

end Optic
end Mol
end Plaquette
