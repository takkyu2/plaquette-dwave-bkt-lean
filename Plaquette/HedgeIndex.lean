module

public import Plaquette.HedgeTag
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Reindexing the marked-label sum by adjoining the differentiated pair. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Surface
open Tensor
namespace Hedge
set_option synthInstance.maxSize 4096

variable {I : Type} [Fintype I] [DecidableEq I]


open Grove

theorem one_index (v w : I → ℂ) (M : Book I) (i : I) :
    (∑ s : Fock I, if i ∈ s then mon v (s.erase i) * w i * M s else 0) =
      ∑ s, mon v s * (w i * tag i M s) := by
  have he := Grove.sum_insert i (fun t => mon v t * w i * M (insert i t))
  refine Eq.trans ?_ (he.trans ?_)
  · refine sum_congr rfl fun s _ => ?_
    by_cases h : i ∈ s <;> simp [h]
  · refine sum_congr rfl fun t _ => ?_
    by_cases h : i ∈ t <;> simp [tag_at,h,mul_assoc]

theorem reindex (v w : I → ℂ) (M : Book I) :
    (∑ s : Fock I, (∑ i ∈ s, mon v (s.erase i) * w i) * M s) = poly (act w M) v := by
  have he (s : Fock I) : (∑ i ∈ s, mon v (s.erase i) * w i) * M s =
      ∑ i, if i ∈ s then mon v (s.erase i) * w i * M s else 0 := by
    rw [← sum_filter,Finset.sum_mul,show univ.filter (fun i => i ∈ s) = s by ext; simp]
  simp_rw [he]
  rw [sum_comm]
  simp_rw [one_index]
  rw [sum_comm]
  simp only [poly,act_at,Finset.mul_sum]

end Hedge
end Surface
end Plaquette
