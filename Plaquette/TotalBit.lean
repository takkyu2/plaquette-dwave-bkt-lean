module

public import Plaquette.Tally
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Count every occupied mode of a coarse cell once, including all intermediate beads. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Odd
open scoped symmDiff

open Tensor Square Net
set_option synthInstance.maxSize 4096

abbrev Labels (n r m : ℕ) := RealIndex n r m × Bool

variable {n r m q : ℕ} {l : Local.Levels} {U d g lam μ β : ℝ}


def totalCount (x : Site n) (s : Space n r m) := ∑ z, tally (place x z) s
def pbit (i : Labels n r m) (x : Site n) := oddBit (totalCount x i.1.val)

theorem count_real (x : Site n) (s : Space n r m) :
    (totalCount x s : ℝ) =
      charge (field (fun y => if y = x then 1 else 0)) s := by
  let f := fun i : Modes n r m => if i ∈ s then
    (if i.1 = x then (1:ℝ) else 0) else 0
  have hs : charge (field (fun y => if y = x then 1 else 0)) s = ∑ i, f i := by
    simp only [charge,field,f,← sum_filter,filter_mem_eq_inter,univ_inter]
  rw [hs,Fintype.sum_prod_type,sum_eq_single_of_mem x (mem_univ _)]
  · simp only [totalCount,tally,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
    have he (z : Face r m) :
        (∑ i, if place x z i ∈ s then (1:ℝ) else 0) =
          ∑ j, ∑ b, f (x,(z.1,z.2,j),b) := by
      rw [← Equiv.sum_comp enumerate,Fintype.sum_prod_type]
      exact sum_congr rfl fun j _ => sum_congr rfl fun b _ => by
        change (if place x z (Local.slot j b) ∈ s then (1:ℝ) else 0) = _
        rw [place_eq]; simp [f]
    simp only [he,Face,Square.Orb,Fintype.sum_prod_type]
  intro y _ hy
  simp [f,hy]

theorem oddbit_total {T : Type} [Fintype T] (c : T → ℕ) :
    test (oddBit (∑ i, c i)) ≤ ∑ i, test (oddBit (c i)) := by
  have ht (i : T) (_ : i ∈ (univ:Finset T)) := test_nn (oddBit (c i))
  by_cases h : ∃ i, oddBit (c i) = true
  · obtain ⟨i,hi⟩ := h
    apply le_trans _ (single_le_sum ht (mem_univ i))
    rw [hi]; unfold test; split <;> norm_num
  push Not at h
  have hh : 2 ∣ ∑ i, c i := by
    refine dvd_sum fun i _ => ?_
    specialize h i
    simp [oddBit] at h
    omega
  rw [show oddBit (∑ i, c i) = false by simp [oddBit]; omega]
  exact sum_nonneg ht

end Odd
end Plaquette
