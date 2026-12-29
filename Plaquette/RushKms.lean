module

public import Plaquette.RushBasis
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Thermal conjugation as a change of scalar kernel. The imaginary shift has no volume dependence. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Charge
open Matrix NormedSpace Filter Topology
open scoped Matrix.Norms.L2Operator ComplexConjugate
variable {ι κ J : Type} [Fintype κ] [DecidableEq κ]
  {A B C D X Y W H : CM κ} {K R a b t u v : ℝ} {s : Bool} {z : ℂ}

open MeasureTheory

variable [Nonempty κ]

def weight (b u : ℝ) := Complex.exp ((b:ℂ)^2 - ((u:ℂ)-2*b)^2/4)

theorem smear_entry (h : H.IsHermitian) (a b : ℝ) (X : CM κ) (i j : κ) :
    axes h (smooth a b H X) i j = weight b (a*diff h i j) * axes h X i j := by
  have hh := smooth_commute h ((entryLinearMap ℂ ℂ i j).comp (axes h).toLinearMap) a b X
  simp only [LinearMap.comp_apply,entryLinearMap_apply,AlgEquiv.toLinearMap_apply,
    trail,map_smul,smul_eq_mul,diagonal_act,← mul_assoc] at hh
  rw [hh,integral_mul_const,integral_kernel]
  rfl

omit [Nonempty κ] in
theorem shift (ha : 0 < a) (u v : ℝ) :
    Complex.exp u * weight 0 (a*(u-v)) = weight a⁻¹ (a*(u-v)) * Complex.exp v := by
  rw [weight,weight,← Complex.exp_add,← Complex.exp_add]
  congr 1
  push_cast
  have hn : (a:ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  field_simp
  ring

theorem bridge (h : H.IsHermitian) (ha : 0 < a) (X : CM κ) :
    exp H * smooth a 0 H X = smooth a a⁻¹ H X * exp H := by
  apply (axes h).injective
  rw [map_mul,map_mul,through,on_diag,exp_diag]
  ext i j : 1
  rw [diagonal_mul,mul_diagonal,smear_entry,smear_entry,← mul_assoc,diff,shift ha]
  ring

end Charge
end Plaquette
