module

public import Plaquette.FerryShape
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Subtracting at amplitude zero cancels all sets missing the edge. The remaining sets enumerate both choices of its original status. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Ferry
open scoped Classical
open Filter Topology Polymer Harmonic Seed.Coat Coarse.Choices
variable {n N d m : ℕ} {e f : Bond n} {c : ℤ} {A B : Part n}
  {u v : Current n} {F H : Errors n} {a δ r ε : ℝ} {x y z : Site n} {w w₀ : Winding}

theorem cover (he : e ∉ A) (u : Current n) :
    outer a A u = base a (u e) * outer a (insert e A) u := by
  have hh : Aᶜ = insert e (insert e A)ᶜ := by
    ext f;by_cases hf : f=e <;> simp [hf,he]
  rw [outer,hh,prod_insert (by simp),outer]

theorem shifted (he : e ∉ A) (u : Current n) :
    value a (move a δ e c F) (insert e A) (u + Pi.single e c) =
      δ * (value a F A u + value a F (insert e A) u) := by
  have hh : cut (insert e A) (u + Pi.single e c) - Pi.single e c =
      cut (insert e A) u := by
    funext f
    by_cases hf : f=e <;> simp [cut,hf]
  have hk : cut A (cut (insert e A) u) = cut A u := by
    funext f
    by_cases hf : f ∈ A <;> simp [cut,hf]
  have ho : outer a (insert e A) (u + Pi.single e c) = outer a (insert e A) u := by
    refine prod_congr rfl fun f hf => ?_
    have hn : f ≠ e := fun h => (mem_compl.mp hf) (h ▸ mem_insert_self ..)
    simp [hn]
  rw [value,move,ite_eq_left (mem_insert_self ..),hh,merge,erase_insert he,hk,ho,value,
    cover he,value,show cut (insert e A) u e = u e by simp [cut]]
  ring

theorem split_sum (a δ : ℝ) (e : Bond n) (c : ℤ) (F : Errors n) (u : Current n) :
    (∑ A ∈ univ.powerset, value a (move a δ e c F) A (u + Pi.single e c)) -
    (∑ A ∈ univ.powerset, value a (move a 0 e c F) A (u + Pi.single e c)) =
      δ * (∑ A ∈ univ.powerset, value a F A u) := by
  have he : e ∉ univ.erase e := notMem_erase _ _
  rw [← sum_sub_distrib,← insert_erase (mem_univ e),sum_powerset_insert he,sum_powerset_insert he,
    ← sum_add_distrib,← sum_add_distrib,mul_sum]
  refine sum_congr rfl fun A h => ?_
  have hn : e ∉ A := fun hx => he (mem_powerset.mp h hx)
  rw [shifted hn,shifted hn,zero_mul,sub_zero]
  simp [value,move,hn]

end Ferry
end Plaquette
