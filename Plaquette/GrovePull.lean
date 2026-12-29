module

public import Plaquette.GroveSign
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The electronic heat evolution respects restrictions and permutations of odd labels. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Surface
open Matrix Tensor Mirror Filter Topology
open scoped Kronecker Matrix.Norms.Operator
namespace Grove
set_option synthInstance.maxSize 4096

variable {I J κ C α : Type} [DecidableEq I] [DecidableEq J]
    [Fintype κ] [DecidableEq κ] [Fintype C] [DecidableEq C]
    {o : I → ℕ} {p : J → ℕ}

variable (e : I ↪ J)

def pull (κ : Type) (o : I → ℕ) (p : J → ℕ) : Table κ J →ₗ[ℝ] Table κ I where
  toFun X s := Wedge.sign o (p ∘ e) s • X (s.map e)
  map_add' := by intro X Y; funext s; simp [smul_add]
  map_smul' := by intro c X; funext s; simp [smul_comm c]

omit [DecidableEq I] [DecidableEq J] [Fintype κ] [DecidableEq κ] in
theorem pull_eq (o : I → ℕ) (p : J → ℕ) (X : Table κ J) (s : Fock I) :
    pull e κ o p X s = Wedge.sign o (p ∘ e) s • X (s.map e) := rfl

variable [Fintype I] [Fintype J]

theorem pull_drive (ho : Function.Injective o) (hp : Function.Injective p)
    (H : Sq κ) (F : J → Sq κ) (X : Table κ J) :
    pull e κ o p (driving H p F X) = driving H o (F ∘ e) (pull e κ o p X) := by
  funext s
  rw [pull_eq,drive,drive,pull_eq,smul_add,Matrix.mul_smul,sum_map,Finset.smul_sum]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  rw [pull_eq,erase_map,Matrix.mul_smul,smul_smul,smul_smul]
  dsimp only [Function.comp_apply]
  have hh := erase_sign e ho hp hi
  have hw := Wedge.sq o (p ∘ e) s
  have hv := Wedge.sq o (p ∘ e) (s.erase i)
  congr 1
  linear_combination (Wedge.sign o (p ∘ e) s * Wedge.sign o (p ∘ e) (s.erase i))*hh -
    Wedge.sign o (p ∘ e) s * signAt p (e i) (s.map e) * hv +
    signAt o i s * Wedge.sign o (p ∘ e) (s.erase i) * hw

theorem pull_jets [Nonempty κ] (ho : Function.Injective o) (hp : Function.Injective p)
    (H : α → Sq κ) (F : J → α → Sq κ) (l : List α) :
    pull e κ o p (jets H p F l) = jets H o (F ∘ e) l := by
  induction l with
  | nil =>
    funext s
    rw [pull_eq,jets,jets,origin,origin]
    by_cases hs : s = ∅
    · subst s; simp [Wedge.sign]
    simp [hs]
  | cons u l ih =>
    rw [jets,jets,exp_range _ _ _ (LinearMap.continuous_of_finiteDimensional _)
      (pull_drive e ho hp (H u) (fun i => F i u)),ih]
    rfl

end Grove
end Surface
end Plaquette
