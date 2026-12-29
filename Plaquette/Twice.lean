module

public import Plaquette.TwinAccount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Index the pair currents as an injective sublattice. The rejected sectors are exactly the vectors with an odd coordinate. -/
@[expose] public section
noncomputable section
open Finset Filter Topology
namespace Plaquette
namespace Harmonic



def twice (m : Winding) : Winding := fun i => 2*m i

theorem twice_inj : Function.Injective twice := by
  intro m n h
  funext i
  exact mul_left_cancel₀ (by decide : (2:ℤ) ≠ 0) (congrFun h i)

theorem not_twice {m : Winding} (h : m ∉ Set.range twice) : ∃ i, ¬ Even (m i) := by
  by_contra! hh
  choose f hf using fun i => even_iff_two_dvd.mp (hh i)
  exact h ⟨f,funext fun i => (hf i).symm⟩

theorem size_twice (m : Winding) : size (twice m) = 2*size m := by
  simp [size,twice,abs_mul,mul_add]

theorem square_twice (m : Winding) (a : Bool) : square a (twice m) = (m a : ℝ)^2 := by
  simp [square,twice]

open Classical in
def pairPart (f : Winding → ℝ) (j : Winding) :=
  if h : j ∈ Set.range twice then f h.choose else 0

theorem pairPart_twice (f : Winding → ℝ) (j : Winding) : pairPart f (twice j) = f j := by
  have hj : twice j ∈ Set.range twice := ⟨j,rfl⟩
  classical
  rw [pairPart,dite_eq_left hj,twice_inj hj.choose_spec]

theorem pairPart_supp (f : Winding → ℝ) :
    Function.support (pairPart f) ⊆ Set.range twice := by
  intro m hm
  by_contra h
  exact hm (by simp [pairPart,h])

theorem all_pairs (f : Winding → ℝ) : ∑' j, pairPart f j = ∑' j, f j := by
  rw [← twice_inj.tsum_eq (pairPart_supp f)]
  simp_rw [pairPart_twice]

theorem sum_square (a : Bool) (f : Winding → ℝ) :
    (∑' j, square a j * pairPart f j) = ∑' j : Winding, (j a:ℝ)^2 * f j := by
  have h : Function.support (fun j => square a j * pairPart f j) ⊆ Set.range twice :=
    fun j hj => pairPart_supp f (right_ne_zero_of_mul hj)
  rw [← twice_inj.tsum_eq h]
  simp_rw [square_twice,pairPart_twice]

end Harmonic
end Plaquette
