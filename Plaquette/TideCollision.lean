module

public import Plaquette.TidePair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! Repeated pair tags have zero matrix, even before taking the trace. -/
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

open Grove
variable {H : α → Sq κ} {l : List α} {F : I → Duo κ α}

def swapOdd : Fin 4 ≃ Fin 4 := Equiv.swap 0 2

theorem swap_sign : Wedge.sign Fin.val (Fin.val ∘ swapOdd.toEmbedding) univ = -1 := by
  norm_num [Wedge.sign,Wedge.inversion,Fin.prod_univ_succ,swapOdd,Equiv.swap_apply_def]

theorem twist_four : twist (Fin.val : Fin 4 → ℕ) univ = 1 := by
  norm_num [twist,Wedge.sign_eq,Wedge.flip,Fin.prod_univ_succ]

variable [Nonempty κ]

theorem collision (H : α → Sq κ) (l : List α) (A : Duo κ α) : pair H l A A = 0 := by
  have he := congrFun (pull_jets swapOdd.toEmbedding Fin.val_injective Fin.val_injective
    H (four A A) l) univ
  have hh : four A A ∘ swapOdd.toEmbedding = four A A := by
    funext i
    fin_cases i <;> rfl
  rw [pull_eq,swap_sign,hh,show univ.map swapOdd.toEmbedding = univ from by decide,neg_one_smul] at he
  ext i j
  have h := congrFun (congrFun he i) j
  rw [Matrix.neg_apply] at h
  rw [pair,Matrix.zero_apply]; linarith only [h]

def tr (A : Duo κ α) : Duo κ α := fun b z => (A b z)ᵀ

theorem pair_tr (H : α → Sq κ) (l : List α) (A B : Duo κ α) :
    (pair H l A B)ᵀ = pair (fun z => (H z)ᵀ) l.reverse (tr A) (tr B) := by
  have he := jets_tr Fin.val H (four A B) l
  have hh : (fun i z => (four A B i z)ᵀ) = four (tr A) (tr B) := by
    funext i;fin_cases i <;> rfl
  rw [twist_four,one_smul,hh] at he
  exact he

end Tide
end Surface
end Plaquette
