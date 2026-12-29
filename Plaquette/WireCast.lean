module

public import Plaquette.IntraValid
public import Plaquette.Phasor
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The real and complex matrix representations as real algebra maps, with exact involutions. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Cellar
open Matrix NormedSpace Tensor Plaquette.Lattice Crown Filter Topology
open scoped Matrix.Norms.L2Operator
variable {ι κ α : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

variable {J : Type} [Fintype J] [DecidableEq J]
open scoped Kronecker

open Local
variable {l : Levels} {d U : ℝ}

variable {M : Tag J → Rep κ} {i j : Tag J} {A B : Op Orb} {X Y : Sq κ}

open Beads
variable {r t q γ w a b c u v s δ ε : ℝ} {p n : ℕ} {f : ℕ → Tag J}
  {D : Finset (Tag J)} {Y₁ Y₂ : Double J} {z : Seen (Tag J)}
  {E : Corner (Deck J) κ} {H : Sq κ}

variable {β g : ℝ}

namespace Wire
variable {D F : Rep κ} {z w' : ℂ} {C Z : CM κ}

def tint (κ : Type) [Fintype κ] [DecidableEq κ] : Sq κ →ₐ[ℝ] CM κ :=
  AlgHom.mk' { toFun := liftR
               map_zero' := by ext; simp
               map_one' := liftR_one
               map_add' := liftR_add
               map_mul' := liftR_mul } (by
    intro c x
    change liftR _ = _ • liftR _
    ext; simp [Complex.real_smul])

def double (κ : Type) [Fintype κ] [DecidableEq κ] : CM κ →ₐ[ℝ] Sq (κ × Bool) :=
  AlgHom.mk' { toFun := dbl
               map_zero' := by ext ⟨i,u⟩ ⟨j,v⟩; cases u <;> cases v <;> simp [dbl]
               map_one' := dbl_one
               map_add' := dbl_add
               map_mul' := dbl_mul } (by
    intro c x
    change dbl _ = _ • dbl _
    ext ⟨i,u⟩ ⟨j,v⟩
    cases u <;> cases v <;> simp [dbl,Complex.real_smul])

theorem tint_agree (X : Sq κ) : tint κ X = liftR X := rfl
theorem double_agree (X : CM κ) : double κ X = dbl X := rfl

theorem tint_adjoint (X : Sq κ) : (tint κ X)ᴴ = tint κ Xᵀ := by
  ext i j
  simp [tint_agree]

theorem tint_exp (X : Sq κ) : tint κ (exp X) = exp (tint κ X) := liftR_exp _
theorem tint_trace (X : Sq κ) : (tint κ X).trace = X.trace := liftR_trace _
theorem double_exp (X : CM κ) : double κ (exp X) = exp (double κ X) := dbl_exp _
theorem double_adjoint (X : CM κ) : (double κ X)ᵀ = double κ Xᴴ := dbl_star _

theorem double_injective (κ : Type) [Fintype κ] [DecidableEq κ] :
    Function.Injective (double κ) := by
  intro X Y h
  ext i j
  apply Complex.ext
  · exact congrFun (congrFun h (i,false)) (j,false)
  exact congrFun (congrFun h (i,true)) (j,false)

theorem scalar_exp (z : ℂ) : exp (z • (1:CM κ)) = Complex.exp z • (1:CM κ) := by
  have hh : Continuous (algebraMap ℂ (CM κ)) := by
    simp only [funext (Algebra.algebraMap_eq_smul_one (A:=CM κ) (R:=ℂ))]
    exact continuous_id.smul continuous_const
  simpa only [Algebra.algebraMap_eq_smul_one,Complex.exp_eq_exp_ℂ] using
    (map_exp _ hh z).symm

theorem anticancel (X : CM κ) : exp (-X) * exp X = 1 := by
  rw [← Matrix.exp_add_of_commute _ _ (Commute.refl X).neg_left,neg_add_cancel,exp_zero]
theorem cancel (X : CM κ) : exp X * exp (-X) = 1 := by
  rw [← Matrix.exp_add_of_commute _ _ (Commute.refl X).neg_right,add_neg_cancel,exp_zero]

end Wire

end Cellar
end Plaquette
