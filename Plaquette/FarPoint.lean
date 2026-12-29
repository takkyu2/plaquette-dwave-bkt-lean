module

public import Plaquette.PlaneCov
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! Regularity and reflection symmetry of the point kernels, including the diagonal normalization. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Crystal
namespace Far
open Surface Plaquette.Lattice Time Layer Filter Topology
open Crystal (step)
set_option synthInstance.maxSize 4096
variable {n d : ℕ}

variable {X : Type} [Fintype X] [DecidableEq X]
variable {Q : Profile n d → ℝ} {a : Fin n} {b : Cycle d}

omit [DecidableEq X] in
theorem reg (K : X → X → ℝ) : Regular (formOf K) :=
  regular_pull K (π:=id) (fun _ _ => rfl) (fun _ _ => rfl)

theorem points (K : X → X → ℝ) (x y : X) :
    cov (formOf K) (atomAt x) (atomAt y) = (K x y + K y x)/2 := by
  rw [polar]
  simp only [sym,atomAt,add_mul,add_div,sum_add_distrib,ite_mul,one_mul,zero_mul,
    ite_div,zero_div]
  simp

theorem at_point (K : X → X → ℝ) (x : X) : formOf K (atomAt x) = K x x := by
  rw [← (reg K).self,points]; ring

theorem opposite (a : Fin n) (b : Cycle d) (i : Half a d) :
    Opposed a b (atomAt (cells a b false i)) (atomAt (cells a b true i)) := by
  refine ⟨?_,?_,?_⟩
  · funext j; simp only [Function.comp_apply,atomAt,(half_injective a b _).eq_iff]
  · funext j; simp only [Function.comp_apply,atomAt,ite_eq_right (half_disjoint a b _ _),Pi.zero_apply]
  funext j
  simp only [Function.comp_apply,atomAt,ite_eq_right (half_disjoint a b _ _).symm,Pi.zero_apply]

theorem steps (a : Fin n) (x : Grid n d) :
    ∃ b, Opposed a b (atomAt (step a x)) (atomAt x) := by
  obtain ⟨⟨i,t⟩,rfl⟩ := (flat a d).symm.surjective x
  refine ⟨i+1,?_⟩
  have hb : Crystal.back (i+1) 0 = i := add_right_cancel (behind (i+1))
  have ht := opposite a (i+1) (0,t)
  change Opposed _ _ (atomAt (step a (cell a i t))) (atomAt (cell a i t))
  simpa only [along,cells,in_front,Bool.false_eq_true,ite_false,ite_true,hb] using ht

theorem same (h : Reflections Q) (x y : Grid n d) : Q (atomAt x) = Q (atomAt y) := by
  refine fixed_dirs (fun u => Q (atomAt u)) ?_ x y
  intro i z
  obtain ⟨t,ht⟩ := steps i z
  exact h.turn _ _ _ _ ht.exchange

theorem same_mean (h : Reflections Q) (m : ℝ) (x y : Grid n d) :
    cov Q (atomAt x) (fun _ => m) = cov Q (atomAt y) (fun _ => m) := by
  refine fixed_dirs (fun u => cov Q (atomAt u) (fun _ => m)) ?_ x y
  intro i z
  obtain ⟨t,ht⟩ := steps i z
  exact h.rotate ht.exchange ⟨rfl,rfl⟩

def reset (K : X → X → ℝ) (x y : X) := if x = y then 1 else K x y

theorem reset_value {K : Grid n d → Grid n d → ℝ} (h : Reflections (formOf K))
    (f : Profile n d) :
    formOf (reset K) f = formOf K f + (1-K 0 0) * ∑ x, (f x)^2 := by
  rw [formOf,formOf,Finset.mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  have he := same h x 0
  rw [at_point,at_point] at he
  rw [← sub_eq_iff_eq_add',← sum_sub_distrib,sum_eq_single x]
  · simp [reset,he]; ring
  · intro y _ hy
    rw [reset,ite_eq_right (Ne.symm hy),sub_self]
  · simp

end Far
end Crystal
end Plaquette
