module

public import Plaquette.RoseElectronic
public import Plaquette.RoseInside
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Restriction of an electronic layer to either half of a cut. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Surface
open Tensor
namespace Rose
set_option synthInstance.maxSize 4096

open Crystal Canopy
variable {n d : ℕ} {T : Type} [DecidableEq T] [Fintype T] {r : T → T}
    {a : Fin n} {b : Cycle d} {A : Pair T}

def leaf (a : Fin n) (j : Fin (d+1)) (z : Crystal.Slice a d × T) : Half a d × T :=
  ((j,z.1),z.2)

def shoot (a : Fin n) (d : ℕ) (A : Pair T) (e : Bool) (z : Crystal.Slice a d × T) :=
  A e z.2 * (area n d)⁻¹

def ray (a : Fin n) (b : Cycle d) (r : T → T) (A : Pair T) (j : Fin (d+1)) (e : Bool) :=
  panel (routed a b r) (leaf a j) (shoot a d A e)

theorem plane_act (a : Fin n) (A : Pair T) (y : Cycle d) (e : Bool) :
    act (layers a d A y e) = ∑ z, shoot a d A e z • tag (cell a y z.1,z.2) := by
  rw [act_eq,Fintype.sum_prod_type,← Equiv.sum_comp (flat a d).symm,
    Fintype.sum_prod_type,Fintype.sum_prod_type]
  change ∑ x, ∑ t, ∑ u, layers a d A y e (cell a x t,u) • tag (cell a x t,u) = _
  rw [sum_eq_single y]
  · simp only [layers,line,plane_eval,cell_ax,ite_true,shoot]
  · intro x _ h
    simp [layers,line,plane_eval,cell_ax,h]
  · simp

theorem ray_left (a : Fin n) (b : Cycle d) (r : T → T) (A : Pair T) (j : Fin (d+1))
    (e : Bool) :
    ray a b r A j e false = -act (layers a d A (ahead b j) e) := by
  simp only [ray,panel,Finset.sum_apply,Pi.smul_apply,single,Bool.false_eq_true,ite_false,
    smul_neg,Finset.sum_neg_distrib,plane_act]
  rfl

theorem ray_right (a : Fin n) (b : Cycle d) (hr : Function.Involutive r)
    (ha : Flip r A) (j : Fin (d+1)) (e : Bool) :
    ray a b r A j e true =
      if e then act (layers a d A (Crystal.back b j) e)
      else -act (layers a d A (Crystal.back b j) e) := by
  simp only [ray,panel,Finset.sum_apply,Pi.smul_apply,single,ite_true,plane_act]
  let f : Crystal.Slice a d × T → Crystal.Slice a d × T := fun z => (z.1,r z.2)
  have hf : Function.Involutive f := fun z => by simp [f,hr z.2]
  rw [← Equiv.sum_comp (Function.Involutive.toPerm f hf)]
  cases e <;> simp [Function.Involutive.toPerm,f,leaf,shoot,routed,cells,hr _,ha.1,ha.2]
  rw [← Finset.sum_neg_distrib]
  refine sum_congr rfl fun z _ => ?_
  ext M s
  simp

end Rose
end Surface
end Plaquette
