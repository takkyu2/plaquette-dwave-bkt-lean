module

public import Plaquette.ArborFull
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Open subgraphs factor over separated blocks, even before the current cutoff is removed. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Arbor
open Filter Topology Harmonic Polymer Seed.Coat Coarse.Choices Veil Angular
open scoped Classical ComplexConjugate
variable {n N M D : ℕ} {a t b c r : ℝ} {F H : Errors n} {A B S T : Part n} {x y z : Site n}
  {j k : Current n} {e f : Bond n} {θ : Bond n → ℝ}


def openSum (F : Errors n) (N : ℕ) (A : Part n) :=
  ∑ j ∈ box A (2*N), if closed j then F A j else 0

def Interior (A : Part n) := ∀ e ∈ A, ∀ i, cross i (e,false) = 0

theorem Interior.zero (h : Interior A) (hj : On A j) : dir j = 0 := by
  funext i
  refine sum_eq_zero fun e _ => ?_
  by_cases he : e ∈ A
  · rw [h _ he,zero_mul]
  rw [hj _ he,mul_zero]

theorem Interior.equal (h : Interior A) (F : Errors n) (N : ℕ) :
    finite F N A = openSum F N A := by
  refine sum_congr rfl fun j hj => ?_
  simp [legal,h.zero (mem_box.mp hj).1]

theorem mask_short (hA : A.card < side n) (F : Errors n) (N : ℕ) :
    openSum (mask F) N A = openSum F N A := by
  refine sum_congr rfl fun j hj => ?_
  have hh := (short hA).sub (stain_sub (mem_box.mp hj).1)
  rw [mask,ite_eq_left hh]

theorem open_factor (hF : Inputs F) (N : ℕ) :
    Factor (near n) univ (openSum F N) := by
  refine ⟨by simpa [openSum,show closed (0:Current n) by simp [closed,outflow]] using hF.1,?_⟩
  intro A _ B _ ha
  rw [openSum,box_sum ha.disjoint,openSum,openSum,sum_mul_sum]
  refine sum_congr rfl fun j hj => sum_congr rfl fun k hk => ?_
  have hu := (mem_box.mp hj).1
  have hv := (mem_box.mp hk).1
  rw [hF.2 _ _ ha j k hu hv,closed_parts ha hu hv]
  by_cases h₁ : closed j <;> by_cases h₂ : closed k <;> simp [h₁,h₂]

end Arbor
end Plaquette
