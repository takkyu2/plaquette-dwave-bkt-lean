module

public import Plaquette.EVisible
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Sum the assigned electronic weights by the injective change of current. No convergence of a signed ratio is assumed. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Veil
open scoped Classical
open Harmonic Polymer Seed.Coat Filter Topology
variable {n : ℕ} {A B T U : Part n} {w : Winding} {e f : Bond n}
  {j k : Current n} {x y : Site n} {p q r a b d : ℝ}

open Height
variable {u v t : Current n} {F H : Errors n} {N : ℕ}

open Coarse.Choices

theorem assigned_has (hf : Seed.Coat.budget a F) (ha : Big a)
    (x y : Site n) (w : Winding) (hj : j ∈ box A 1) :
    HasSum (fun k : Fiber n w => assigned a F A x y j k.val)
      (∑' u : Height.Sector x y w, value a (layer F j) A u.val) := by
  have hh := (layer_sum hf ha x y w hj).hasSum
  by_cases h : share A j = 0
  · simp only [assigned,value,layer,h,zero_mul,ite_self,tsum_zero]
    exact hasSum_zero
  have hc := (share_info h).2
  have hd := share_period hj h
  apply ((send_inj (x:=x) (y:=y) (w:=w) hd).hasSum_iff _).mp
  · refine hh.congr_fun fun u => ?_
    change assigned a F A x y j (combine u.val j) = _
    rw [assigned,ite_eq_left (And.intro ((combine_source _ hc).mpr u.property.1)
      (combine_stains _ _)),combine_red _ _ _ (mem_box.mp hj).1,value,layer,mul_assoc]
  intro k hk
  rw [assigned,ite_eq_right (fun he => hk (send_mem hc hd k he.1 he.2))]

def kept (a : ℝ) (F : Errors n) (A : Part n) (x y : Site n) (k : Current n) :=
  if Source x y k ∧ Clear (stains k) then red a F A k else 0

theorem kept_has (hf : Seed.Coat.budget a F) (ha : Big a)
    (x y : Site n) (w : Winding) (A : Part n) :
    HasSum (fun k : Fiber n w => kept a F A x y k.val)
      (∑' u : Height.Sector x y w, value a (packet F) A u.val) := by
  have he : (fun u : Height.Sector x y w => value a (packet F) A u.val) =
      (fun u => ∑ j ∈ box A 1, value a (layer F j) A u.val) := by
    funext u
    simp only [value,packet,sum_mul,layer]
  rw [he,Summable.tsum_finsetSum (fun _ hj => layer_sum hf ha x y w hj)]
  exact (hasSum_sum (s:=box A 1) (fun _ hj => assigned_has hf ha x y w hj)).congr_fun
    (fun k => (assign_exact a F x y A k.val).symm)

def reference (a : ℝ) (F : Errors n) (k : Current n) :=
  ∑ A ∈ univ.powerset, red a F A k

theorem current_has (hf : Seed.Coat.budget a F) (ha : Big a)
    (x y : Site n) (w : Winding) :
    HasSum (fun k : Fiber n w =>
      if Source x y k.val ∧ Clear (stains k.val) then reference a F k.val else 0)
      (exactSum a (packet F) x y w) := by
  rw [exactSum,Summable.tsum_finsetSum (fun _ _ => (packet_budget hf ha).value_sum ha x y w _)]
  refine (hasSum_sum (s:=univ.powerset) (fun A _ => kept_has hf ha x y w A)).congr_fun fun k => ?_
  by_cases hc : Source x y k.val ∧ Clear (stains k.val) <;> simp [kept,hc,reference]


end Veil
end Plaquette
