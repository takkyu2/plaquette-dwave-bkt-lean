module

public import Plaquette.WatchFees
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp

/-! A phase discrepancy from one nonzero overlap and a uniform bound on the two-pair state. -/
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


open Surface.Phase Filter Topology

def cap (m : ℕ) := 2+2*(4*(m:ℝ))^6
def error (m : ℕ) := 0.0001/cap m
theorem cap_pos (m : ℕ) : 0 < cap m := by unfold cap;positivity
theorem error_pos (m : ℕ) : 0 < error m := div_pos (by norm_num) (cap_pos _)

variable [Fintype I] {T R : Sq I} {x k r : I → ℝ} {u z : ℝ}

structure Sizes (T R : Sq I) (x : I → ℝ) (u z : ℝ) (m : ℕ) : Prop where
  vacuum : size x ≤ 2*z
  front : size (T *ᵥ x) ≤ 2*z
  back : size (R *ᵥ x) ≤ 2*z
  diff : size ((T-R) *ᵥ x) ≤ (1/10^11)*u^2*z
  pair : size ((T*R) *ᵥ x) ≤ 2*(4*(m:ℝ))^12*z
  same : 0.0006*z ≤ x ⬝ᵥ ((T*R) *ᵥ x)

variable (hu : 0 < u) (hi : u ≤ 1/10^7) (hz : 0 < z)
  (hf : Charges T R (0.001*u)) (hs : Sizes T R x u z m)
include hu hi hz hf hs

theorem controls : Control T R x 2 (0.00002*u) z := by
  have ha := mul_le_mul_of_nonneg_left hs.vacuum (sq_nonneg u)
  have hb := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu.le hi 2) hz.le
  have hc := mul_nonneg (sq_nonneg u) hz.le
  constructor <;> unfold Phase.Small
  · linarith only [hs.back,hz]
  · linarith only [hs.back,hf.right x,ha,hb,hz]
  · linarith only [hs.front,hf.left x,ha,hb,hz]
  · linarith only [hs.diff,hc]
  linarith only [hs.diff,hf.both x,ha,hc]

theorem combined : Phase.Small ((T*R)ᵀ *ᵥ x) (cap m) z := by
  have he := (controls hu hi hz hf hs).three
  unfold Phase.Small at he
  have ht := mul_le_mul_of_nonneg_left (add_le_add he hs.back) (sq_nonneg u)
  have hb := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu.le hi 2) hz.le
  unfold Phase.Small cap
  linarith only [ht,hb,hf.left.combine hf.right hf.swap x,hs.pair,hz,
    show 0 ≤ (4*(m:ℝ))^6*z by positivity,show 0 ≤ (4*(m:ℝ))^12*z by positivity]

theorem loss_at_angle (h : Bridge r k x T R) :
    error m^2*z < 2*(size x - x ⬝ᵥ (cs (4*u) k*x)) := by
  by_contra! hh
  have hm : Phase.Small (x - cs (4*u) k*x) (error m) z := (missing _ _ _).trans hh
  have he := (abs_le.mp (hm.pair (combined hu hi hz hf hs)
    (error_pos m).le (cap_pos m).le hz.le)).2
  rw [sub_dotProduct,dotProduct_comm x,transpose_dot,error,div_mul_cancel₀ _ (cap_pos m).ne'] at he
  have hk : 0.0005*z ≤ (cs (4*u) k*x) ⬝ᵥ ((T*R)ᵀ *ᵥ x) := by
    linarith only [he,hs.same]
  obtain ⟨ht,hc⟩ := small_angle hu (hi.trans (by norm_num))
  have hp : 0 ≤ Real.sin (4*u) := by linarith only [ht,hu]
  have hq := (mul_le_mul_of_nonneg_left hk hp).trans
    (h.upper (controls hu hi hz hf hs) (by norm_num) (by positivity) hz.le (4*u))
  linarith only [hq,mul_le_mul_of_nonneg_right ht hz.le,mul_le_mul_of_nonneg_right hc hz.le,
    mul_le_mul_of_nonneg_right hi (show 0 ≤ u*z by positivity),mul_pos hu hz]

end Fold


end Dimer
end Mol
end Plaquette
