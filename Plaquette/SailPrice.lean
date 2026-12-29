module

public import Plaquette.SailTrace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp

/-! Quantitative equilibrium curvature from the phase deficit, uniform in the crystal size. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open scoped Plaquette.Seven Matrix.Norms.Operator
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


open Surface.Phase Filter Topology

open NormedSpace

variable (S : Solid n) (a : Fin n) (b : Cycle d)

variable (h : Band n d g β) (w : Window N m δ β)
include h w

theorem physical_winding (x : ℝ) :
    Tendsto (winding S a b g β δ N m x) atTop
      (𝓝 (Real.exp (-β*(-S.baseline d)) *
          (twistZ (S.physical d g) a b g S.ξ S.ζ β x).re)) := by
  have he : slab S g a b = openSide S g a b - ((-S.baseline d)/2) • 1 := by
    rw [openSide,neg_div,neg_smul,sub_neg_eq_add,sub_add_cancel]
  have ht := wind_limit S a b h.pos.le w x
  rw [he,shifted_run] at ht
  rw [phase_Z S g a b h.hd h.even]
  exact ht

theorem unperturbed :
    Z S h.hd g β =
      Real.exp (-β*(-S.baseline d)) * (twistZ (S.physical d g) a b g S.ξ S.ζ β 0).re := by
  refine tendsto_nhds_unique (base_limit S a b h w) ?_
  refine (physical_winding S a b h w 0).congr' (Eventually.of_forall fun j => ?_)
  have he (I : Type) (f v : I → ℝ) : cs 0 f * v = v := by ext; simp [cs]
  rw [winding,he]
  rfl

theorem stiffness_cost :
    error m ^ 2 ≤ β * Mirror.response β (twistZ (S.physical d g) a b g S.ξ S.ζ β) *
      (4*angle n d (β*g^2))^2 := by
  have ht := ((base_limit S a b h w).sub
    (physical_winding S a b h w (4*angle n d (β*g^2)))).const_mul 2
  have hu := ge_of_tendsto ht ((deficit S a b h w).mono fun _ hj => hj.le)
  apply le_of_mul_le_mul_right _ (Z_pos S h.hd g β)
  refine hu.trans ?_
  rw [unperturbed S a b h w]
  have he := trace_cost S g a b h.hd h.even h.pos.le h.hb
    (mul_pos (by norm_num : (0:ℝ) < 4) h.turn)
  dsimp only at he
  linarith only [mul_le_mul_of_nonneg_left he (Real.exp_pos (-β*(-S.baseline d))).le]

def floor (m : ℕ) := error m ^ 2 / (16*10^14)
omit h w in
theorem floor_pos (m : ℕ) : 0 < floor m := div_pos (sq_pos_of_pos (error_pos m)) (by norm_num)

theorem stiffness :
    floor m * g^2 ≤ Mirror.response β (twistZ (S.physical d g) a b g S.ξ S.ζ β) / width n d := by
  have ht := stiffness_cost S a b h w
  have hu := width_pos n d
  have hg := h.pos
  have hb := h.hb
  rw [mul_pow,h.turn_sq,spreadCost] at ht
  rw [floor]
  field_simp at ht ⊢
  linarith only [ht]

end Fold


end Dimer
end Mol
end Plaquette
