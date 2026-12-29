module

public import Plaquette.SquareParity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Identifying the block signal with the physical electronic quadratic form. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Surface
open Matrix Tensor Mirror Filter Topology NormedSpace
open scoped Kronecker Matrix.Norms.Operator
namespace SquareBlock
open Crystal Local Plaquette.Lattice
set_option synthInstance.maxSize 4096
variable {n d M m R N : ℕ} {g β : ℝ} {X ι : Type} [Fintype X] [DecidableEq X]
    [Fintype ι] [DecidableEq ι]

variable {α : Type}
open Rose (act obs)
open Lattice.Time (partition)

theorem two (K : α → Op ι) (l : List α) (F : X → Duo (Fock ι) α) (u : X → ℝ) (Z : ℝ) :
    obs K l F Z (act u * act u) = unscaled K l F u / Z := by
  have he : act u = Tide.smear (Function.Embedding.refl X) u := rfl
  rw [he,Tide.smear_mul,unscaled]
  simp only [Tide.weigh,map_sum,map_smul,Tide.mark_one,Function.Embedding.refl_apply,
    smul_eq_mul,Finset.sum_div,quartet,Tide.pair,mul_div_assoc,mul_assoc]

omit [DecidableEq X] in
theorem scaled (K : α → Op ι) (l : List α) (F : X → Duo (Fock ι) α) (u : X → ℝ) (c : ℝ) :
    unscaled K l F (fun i => u i / c) = unscaled K l F u / c^2 := by
  simp only [unscaled,Finset.sum_div]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by simp only [div_eq_mul_inv]; ring

theorem uniform (H : Op ι) (σ : Grid n d → Fin M → Orb → ι) (β : ℝ) (m : ℕ) :
    Rose.signal (obs (thermal H β) (reel m) (code σ) (partition H β)) (probe M m) =
    irForm H β σ m (fun _ => (volume n d)⁻¹) := by
  let f := fun _ : Grid n d => (volume n d)⁻¹
  have ht : Rose.flatLine n d (probe M m) false =
      fun i => weigh f i / gain M m := by
    funext i; simp [Rose.flatLine,probe,weigh,f];ring
  rw [Rose.signal,ht,two,scaled,irForm,physical,div_div,mul_comm (gain M m ^ 2)]

end SquareBlock
end Surface
end Plaquette
