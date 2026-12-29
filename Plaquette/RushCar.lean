module

public import Plaquette.RushTail
public import Plaquette.CAR
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Both directions of each labelled orbital in the occupation matrices. -/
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

def basic (p : ι × Bool) :=
  if p.2 then (liftR (create order p.1))ᴴ else liftR (create order p.1)

@[simp] theorem basic_adjoint (p : ι × Bool) : basic (toggle p) = (basic p)ᴴ := by
  rcases p with ⟨i,s⟩
  cases s <;> simp [basic,toggle]

omit [Fintype ι] in
theorem spin_one : liftR (1 : Op ι) = 1 := by
  ext i j;by_cases e : i=j <;> simp [e,Matrix.one_apply]

theorem plus (i j : ι) : kick true (basic (i,false)) (basic (j,false)) = 0 := by
  have he := congrArg liftR (car_pp order order_injective i j)
  rw [liftR_add,liftR_mul,liftR_mul] at he
  exact he.trans (by ext;simp)

theorem cross (i j : ι) : kick true (basic (i,true)) (basic (j,false)) =
    if i=j then 1 else 0 := by
  have he := congrArg liftR (car_mp order order_injective i j)
  rw [liftR_add,liftR_mul,liftR_mul,
    show liftR (create order i)ᵀ = (liftR (create order i))ᴴ by ext; simp] at he
  refine he.trans ?_
  split
  · exact spin_one
  ext;simp

theorem anti (p q : ι × Bool) :
    kick true (basic p) (basic q) = if toggle p = q then 1 else 0 := by
  rcases p with ⟨i,s⟩
  rcases q with ⟨j,t⟩
  cases s <;> cases t
  · rw [plus];simp [toggle]
  · rw [odd_kick,add_comm,← odd_kick,cross]
    simp [toggle,eq_comm]
  · rw [cross];simp [toggle]
  have he := congrArg Matrix.conjTranspose (plus j i)
  rw [odd_kick,conjTranspose_add,conjTranspose_mul,conjTranspose_mul,conjTranspose_zero] at he
  simpa only [basic,odd_kick,ite_true,ite_false,toggle,Equiv.coe_fn_mk,Bool.not_true,Bool.false_eq_true,Prod.mk.injEq,
    and_false] using he

end Charge
end Plaquette
