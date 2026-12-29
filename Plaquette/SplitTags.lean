module

public import Plaquette.Port
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! Parity of the shuffle that separates left from right. The split need not respect the chosen order of labels. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Surface
open Tensor Mirror
open scoped Kronecker


variable {ι : Type} [DecidableEq ι] (p : ι → Bool) (o : ι → ℕ) (s : Fock ι)

def leftTags := s.filter (fun i => p i = false)
def rightTags := s.filter (fun i => p i = true)

theorem tags_union : leftTags p s ∪ rightTags p s = s := by
  ext i; cases hi : p i <;> simp [leftTags,rightTags,hi]

omit [DecidableEq ι] in
theorem tags_disjoint : Disjoint (leftTags p s) (rightTags p s) := by
  rw [disjoint_left]
  intro i hi hh
  have he := (mem_filter.mp hi).2
  have hf := (mem_filter.mp hh).2
  simp [he] at hf

theorem tags_eraseL {i : ι} (hi : i ∈ leftTags p s) :
    leftTags p (s.erase i) = (leftTags p s).erase i ∧
    rightTags p (s.erase i) = rightTags p s := by
  have he := (mem_filter.mp hi).2
  constructor <;> ext j <;> by_cases h : j = i <;>
    simp [leftTags,rightTags,h,he]

theorem tags_eraseR {j : ι} (hj : j ∈ rightTags p s) :
    leftTags p (s.erase j) = leftTags p s ∧
    rightTags p (s.erase j) = (rightTags p s).erase j := by
  have he := (mem_filter.mp hj).2
  constructor <;> ext i <;> by_cases h : i = j <;>
    simp [leftTags,rightTags,h,he]

def shuffle := ∏ i ∈ leftTags p s, signAt o i (rightTags p s)

theorem sign_split (i : ι) : signAt o i s = signAt o i (leftTags p s) * signAt o i (rightTags p s) := by
  rw [Wedge.sign_eq,Wedge.sign_eq,Wedge.sign_eq,← prod_union (tags_disjoint p s),tags_union]

theorem shuffle_L {i : ι} (hi : i ∈ leftTags p s) :
    shuffle p o s * signAt o i (leftTags p s) = signAt o i s * shuffle p o (s.erase i) := by
  rw [shuffle,shuffle,(tags_eraseL p s hi).1,(tags_eraseL p s hi).2,sign_split p o s i,
    ← mul_prod_erase (leftTags p s) (fun k => signAt o k (rightTags p s)) hi]
  ring

theorem shuffle_R (ho : Function.Injective o) {j : ι} (hj : j ∈ rightTags p s) :
    shuffle p o s * (signAt o j (rightTags p s) * (-1)^(leftTags p s).card) =
      signAt o j s * shuffle p o (s.erase j) := by
  rw [shuffle,shuffle,(tags_eraseR p s hj).1,(tags_eraseR p s hj).2,sign_split p o s j]
  have hm (i : ι) (hi : i ∈ leftTags p s) :
      signAt o i (rightTags p s) * (-1) =
        Wedge.flip (o i) (o j) * signAt o i ((rightTags p s).erase j) := by
    have hne : o i ≠ o j := ho.ne fun h => disjoint_left.mp (tags_disjoint p s) hi (h.symm ▸ hj)
    have he := sign_insert o i (notMem_erase j (rightTags p s))
    rw [insert_erase hj] at he
    rw [he,Wedge.flip]
    split_ifs <;> first | omega | ring
  have hh := prod_congr (rfl : leftTags p s = _) hm
  rw [prod_mul_distrib,prod_const,prod_mul_distrib,← Wedge.sign_eq] at hh
  rw [mul_left_comm,hh]
  ring

end Surface
end Plaquette
