module

public import Plaquette.GroveOrder
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Moving an arbitrary number of whole pairs across a reflection cut. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Surface
open Matrix Tensor Mirror Filter Topology
open scoped Kronecker Matrix.Norms.Operator
namespace Grove
set_option synthInstance.maxSize 4096

variable {I : Type} {o : I → ℕ}

def side (p : I → Bool) (i : I × Bool) := p i.1

theorem left_both (p : I → Bool) (s : Fock I) :
    leftTags (side p) (both s) = both (leftTags p s) := by
  ext ⟨i,b⟩
  rw [leftTags,Finset.mem_filter,both,both,mem_product,mem_product,leftTags,Finset.mem_filter]
  simp only [mem_univ,and_true,side]

theorem right_both (p : I → Bool) (s : Fock I) :
    rightTags (side p) (both s) = both (rightTags p s) := by
  ext ⟨i,b⟩
  rw [rightTags,Finset.mem_filter,both,both,mem_product,mem_product,rightTags,Finset.mem_filter]
  simp only [mem_univ,and_true,side]

theorem sign_other (ho : Function.Injective o) {i : I} (b : Bool)
    {s : Fock I} (hi : i ∉ s) : signAt (rank o) (i,b) (both s) = 1 := by
  rw [Wedge.sign_eq,pack_prod]
  refine prod_eq_one fun j hj => ?_
  have hn := ho.ne (show j ≠ i by rintro rfl; contradiction)
  have he (q : Bool) : rank o (j,q) < rank o (i,b) ↔ o j < o i := by
    cases b <;> cases q <;> simp only [rank,Bool.toNat_true,Bool.toNat_false] <;> omega
  simp only [Wedge.flip,he]
  split <;> norm_num

theorem pair_shuffle (ho : Function.Injective o) (p : I → Bool) (s : Fock I) :
    shuffle (side p) (rank o) (both s) = 1 := by
  rw [shuffle,left_both,right_both,pack_prod]
  refine prod_eq_one fun i hi => ?_
  have hh := disjoint_left.mp (tags_disjoint p s) hi
  rw [sign_other ho _ hh,sign_other ho _ hh,one_mul]

theorem pair_turn (s : Fock I) : turn (both s) = (-1:ℝ)^s.card := by
  rw [turn,card_both]
  suffices ∀ n : ℕ, (-1:ℝ)^((2*n).choose 2) = (-1:ℝ)^n from this _
  intro n
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Nat.mul_succ,Nat.choose_succ_succ,Nat.choose_succ_succ (2*n) 1,
      Nat.choose_one_right,Nat.choose_one_right,pow_add,pow_add,pow_add,ih]
    norm_num [pow_mul,pow_succ]

end Grove
end Surface
end Plaquette
