module

public import Plaquette.Jets
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity

/-! Recover the full marked evolution from the limit of the two half evolutions. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Surface
open Tensor Mirror
open scoped Kronecker Matrix.Norms.Operator
open NormedSpace Filter Topology


variable {κ ι : Type} [Fintype κ] [DecidableEq κ] [DecidableEq ι] [Fintype ι]


variable {C α : Type} [Fintype C] [DecidableEq C]


variable (a : Slice C κ α) (P : Sq κ) (p : ι → Bool) (o : ι → ℕ) (ho : Function.Injective o)
  (A B : ι → α → Sq κ)

def sources (i : ι) (u : α) :=
  if p i then P ⊗ₖ B i u else (A i u * P) ⊗ₖ (1:Sq κ)

omit [DecidableEq C] in
include ho in
theorem merge_speed (u : α) (X : PairTable (κ × κ) ι) :
    mergeTags (κ × κ) p o ((a.speed P A B u).operator o X) =
    driving (a.rate u) o (fun i => sources P p A B i u) (mergeTags (κ × κ) p o X) := by
  funext s
  simp only [merge_apply,drive,Slot.op_eq,Slot.apply,Slice.speed,zero_mul,smul_zero,
    sum_const_zero,add_zero,smul_add,Matrix.mul_smul]
  congr 1
  let f := fun i => signAt o i s • (shuffle p o (s.erase i) •
    (sources P p A B i u * X (leftTags p (s.erase i)) (rightTags p (s.erase i))))
  have he : ∑ i ∈ s, f i = (∑ i ∈ leftTags p s, f i) + ∑ i ∈ rightTags p s, f i := by
    rw [← sum_union (tags_disjoint p s),tags_union]
  rw [he,Finset.smul_sum,Finset.smul_sum]
  congr 1
  · refine sum_congr rfl fun i hi => ?_
    have hh := tags_eraseL p s hi
    have hp := (mem_filter.mp hi).2
    dsimp [f,sources]
    rw [hp,ite_eq_right Bool.false_ne_true,hh.1,hh.2,smul_smul,smul_smul,shuffle_L p o s hi]
  · refine sum_congr rfl fun i hi => ?_
    have hh := tags_eraseR p s hi
    have hp := (mem_filter.mp hi).2
    dsimp [f,sources]
    rw [hp,ite_eq_left rfl,hh.1,hh.2,smul_smul (signAt o i (rightTags p s)),smul_smul,
      smul_smul,shuffle_R p o s ho hi]

variable [Nonempty κ]
omit [DecidableEq C] in
include ho in
theorem merge_evolution (l : List α) :
    mergeTags (κ × κ) p o (a.runPair P o A B l) =
      jets a.rate o (sources P p A B) l := by
  induction l with
  | nil => rw [Slice.runPair,jets,merge_start]
  | cons u l ih =>
    rw [Slice.runPair,jets,exp_range _ _ _ (LinearMap.continuous_of_finiteDimensional _)
      (merge_speed a P p o ho A B u),ih]

omit [DecidableEq C] in
include ho in
theorem merge_trace (l : List α) (s : Fock ι) :
    (jets a.rate o (sources P p A B) l s).trace =
      shuffle p o s * (a.runPair P o A B l (leftTags p s) (rightTags p s)).trace := by
  rw [← merge_evolution a P p o ho A B l,merge_apply,trace_smul,smul_eq_mul]

end Surface
end Plaquette
