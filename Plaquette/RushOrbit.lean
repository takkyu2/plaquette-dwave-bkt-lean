module

public import Plaquette.RushCar
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The exact Fock generators meet the algebraic orbit bounds. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Charge
open Matrix NormedSpace Filter Topology
open scoped Matrix.Norms.L2Operator ComplexConjugate
variable {ι κ J : Type} [Fintype κ] [DecidableEq κ]
  {A B C D X Y W H : CM κ} {K R a b t u v : ℝ} {s : Bool} {z : ℂ}

variable [Fintype ι] [DecidableEq ι]

theorem square_zero (p : ι × Bool) : basic p * basic p = 0 := by
  have hn : toggle p ≠ p := by rcases p with ⟨i,s⟩; cases s <;> simp [toggle]
  have he := anti p p
  rw [ite_eq_right hn,odd_kick] at he
  ext i j
  have h := congrArg (fun M => M i j) he
  change (basic p * basic p) i j + (basic p * basic p) i j = 0 at h
  exact (add_self_eq_zero.mp h)

theorem basic_norm (p : ι × Bool) : ‖basic p‖ ≤ 1 := by
  have he := anti p (toggle p)
  rw [ite_eq_left rfl,odd_kick,basic_adjoint] at he
  let X := basic p
  have hv : Xᴴ * X = 1-X*Xᴴ := by rw [← he]; simp [X]
  have ht : X*Xᴴ*(X*Xᴴ) = X*Xᴴ := by
    rw [← Matrix.mul_assoc,Matrix.mul_assoc X Xᴴ X,hv,mul_sub,mul_one,← Matrix.mul_assoc,
      show X*X=0 from square_zero _,zero_mul,sub_zero]
  have hh := CStarRing.norm_star_mul_self (x:=X*Xᴴ)
  change ‖(X*Xᴴ)ᴴ * (X*Xᴴ)‖ = _ at hh
  rw [conjTranspose_mul,conjTranspose_conjTranspose,ht] at hh
  have hl : ‖X*Xᴴ‖ ≤ 1 := by nlinarith
  rw [show X*Xᴴ = star (Xᴴ) * Xᴴ by rw [show star Xᴴ = X from conjTranspose_conjTranspose _],
    CStarRing.norm_star_mul_self,Matrix.l2_opNorm_conjTranspose] at hl
  change ‖X‖ ≤ 1
  nlinarith

theorem basics (ι : Type) [Fintype ι] [DecidableEq ι] : Orbit (basic (ι:=ι)) := by
  refine ⟨basic_adjoint,basic_norm,?_,?_⟩
  · intro i
    have hv := anti (i,false) (i,true)
    rw [odd_kick,ite_eq_left (show toggle (i,false) = (i,true) from rfl)] at hv
    rw [add_mul,mul_add,mul_add,square_zero,square_zero,zero_add,add_zero,hv]
  intro i
  rw [variation,sum_eq_single (toggle i)]
  · rw [anti,ite_eq_left (show toggle (toggle i) = i from toggle.symm_apply_apply i),norm_one]
  · intro j _ hj
    have hn : toggle j ≠ i := fun he => hj (toggle.injective (he.trans (toggle.symm_apply_apply i).symm))
    rw [anti,ite_eq_right hn,norm_zero]
  simp

end Charge
end Plaquette
