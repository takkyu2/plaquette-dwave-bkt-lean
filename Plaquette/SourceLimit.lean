module

public import Plaquette.ShiftGerm
public import Plaquette.SurfacePair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases

/-! Convergence of the whole quadratic form, including the equal-block terms. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Surface
open Tensor Mirror
open scoped Kronecker Matrix.Norms.Operator
open NormedSpace Filter Topology


variable {C α : Type} [Fintype C] [DecidableEq C]

variable {κ : Type} [Fintype κ] [DecidableEq κ]


variable {I : Type} [Fintype I]

def quadSum (K : I → I → Bool → Bool → ℝ) (u v : I → ℝ) :=
  ∑ i, ∑ j, (u i * u j * K i j false false + v i * v j * K i j true true -
    u i * v j * K i j false true - v i * u j * K i j true false)

namespace Slice

variable (a : Slice C κ α) (l : List α) (D : I → Duo κ α) (u v : I → ℝ)

def fullGerm (n : ℕ) := germOf (a.vacuum l n)
  (fun i => a.singleV l (D i) n) (fun i j => a.doubleV l (D i) (D j) n) u

theorem sum_gram (n : ℕ) :
    (a.fullGerm l D u n).gram (a.fullGerm l D v n) =
    quadSum (fun i j b c => a.coefficient4 l (D i) (D j) b c n) u v := by
  simp only [fullGerm,germOf,Germ.gram,together,combine,quadSum,coefficient4,sum_dotProduct,
    dotProduct_sum,smul_dotProduct,dotProduct_smul,smul_eq_mul,Finset.mul_sum,← mul_assoc,
    mul_neg,sub_neg_eq_add,sum_add_distrib]
  have e : (∑ i, ∑ j, v i * u j * (a.singleV l (D j) n ⬝ᵥ a.singleV l (D i) n)) =
      ∑ i, ∑ j, u i * v j * (a.singleV l (D i) n ⬝ᵥ a.singleV l (D j) n) := by
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [mul_comm (v _)]
  rw [← e]
  simp only [two_mul,add_mul,sum_add_distrib]
  abel

variable [Nonempty κ] (P : Sq κ)

def responseForm (P : Sq κ) := quadSum
  (fun i j b c => quartet a.rate l (onSide P b (D i)) (onSide P c (D j))) u v

theorem converge_gram (hg : Graded a P) (hd : ∀ i, OddD P (D i)) :
    Tendsto (fun n => (a.fullGerm l D u n).gram (a.fullGerm l D v n))
      atTop (𝓝 (a.responseForm l D u v P)) := by
  simp only [sum_gram,responseForm,quadSum]
  refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
  have he := a.quartet_limit P l (D i) (D j) hg (hd i) (hd j)
  exact (((((he false false).const_mul _).add ((he true true).const_mul _)).sub
    ((he false true).const_mul _)).sub ((he true false).const_mul _))

def blank (H : α → Sq κ) (l : List α) :=
  (jets H (Fin.val : Fin 4 → ℕ) 0 l ∅).trace

theorem vacuum_limit (hg : Graded a P) :
    Tendsto (fun n => a.vacuum l n ⬝ᵥ a.vacuum l n) atTop (𝓝 (blank a.rate l)) := by
  let p := fun _ : Fin 4 => false
  have hs : sources P p (0: Fin 4 → α → Sq κ) 0 = 0 := by
    funext i z; simp [sources,p]
  have he := merge_trace a P p Fin.val Fin.val_injective 0 0 l ∅
  rw [hs] at he
  simp [shuffle,leftTags,rightTags] at he
  rw [blank,he]
  have hh := a.trace_limit P Fin.val (0 : Fin 4 → α → Sq κ) 0 hg (fun _ _ => Grade.zero _ _)
    l ∅ ∅ (by simp)
  simpa only [empty_v,show turn (∅:Fock (Fin 4)) = 1 by simp [turn],one_mul] using hh

end Slice

end Surface
end Plaquette
