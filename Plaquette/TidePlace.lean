module

public import Plaquette.TideSeries
import Mathlib.Tactic.Ring

/-! Row-major placement of slots and exact reversal within one time block. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Surface
open Matrix Tensor Mirror Filter Topology NormedSpace
open scoped Kronecker Matrix.Norms.Operator
namespace Tide
set_option synthInstance.maxSize 4096

variable {I J κ α γ : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype κ] [DecidableEq κ]


variable {R m : ℕ}

def place (s : Fin R) : Fin m ↪ Fin (R*m) where
  toFun j := finProdFinEquiv (s,j)
  inj' := fun _ _ h => (Prod.mk.inj (finProdFinEquiv.injective h)).2

theorem place_iff (s t : Fin R) (i j : Fin m) :
    place s i = place t j ↔ s = t ∧ i = j := by
  change finProdFinEquiv (s,i) = finProdFinEquiv (t,j) ↔ _
  rw [finProdFinEquiv.injective.eq_iff,Prod.mk.injEq]

theorem place_val (s : Fin R) (j : Fin m) : (place s j).val = s.val*m+j.val := by
  change (finProdFinEquiv (s,j)).val = _
  simp [finProdFinEquiv,Nat.mul_comm,Nat.add_comm]

theorem rows (f : Fin (R*m) → α) :
    List.ofFn f = (List.finRange R).flatMap (fun i => List.ofFn (fun j => f (place i j))) := by
  rw [List.ofFn_mul,List.flatMap_def]
  congr 1
  change _ = (List.ofFn (id : Fin R → Fin R)).map _
  rw [List.map_ofFn]
  congr 1
  funext i
  congr 1
  funext j
  exact congrArg f (Fin.ext (place_val _ _).symm)

theorem backwards (f : Fin m → α) : (List.ofFn f).reverse = List.ofFn (fun j => f j.rev) := by
  apply List.ext_getElem
  · simp
  intro i hi hj
  rw [List.getElem_reverse,List.getElem_ofFn,List.getElem_ofFn]
  congr 1
  apply Fin.ext
  simp [Fin.rev]
  omega

end Tide
end Surface
end Plaquette
