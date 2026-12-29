module

public import Plaquette.GroveInsert
public import Plaquette.GroveOverlap
public import Plaquette.BirchVector
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Boundary contractions with repeated and distinct pairs. -/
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

variable [Fintype I] [Fintype J] {τ : Type} [Fintype τ] [DecidableEq τ]

variable {H : α → Sq τ} {F : J → Duo τ α} {a : Slice C κ α} {P : Sq κ}
    {D : I → Duo κ α} {p : Bool → I → J}

theorem no_double (l : List α) (n : ℕ) (f : Bool → Signal C α) :
    pairOp l n f * pairOp l n f = 0 := by
  let X := linear l n (f false)
  let Y := linear l n (f true)
  have he : Y*X = -(X*Y) := eq_neg_of_add_eq_zero_left (remove_same ..)
  have hh : X*X+X*X = 0 := remove_same ..
  have hx : X*X = 0 := by
    ext i j
    have ht := congrFun (congrFun hh i) j
    rw [Matrix.add_apply,Matrix.zero_apply] at ht
    exact add_self_eq_zero.mp ht
  change X*Y*(X*Y) = 0
  rw [← mul_assoc, mul_assoc X Y,he,mul_neg,← mul_assoc,hx,zero_mul,neg_zero,zero_mul]

theorem delete_pair (l : List α) (n : ℕ) {i : I} (s : Fock I)
    {f : Bool → Signal C α} (hf : Coupled a f (D i)) :
    pairOp l n f *ᵥ slab a l D s n =
      if i ∈ s then 0 else slab a l D (insert i s) n := by
  by_cases hi : i ∈ s
  · have he := insert_pair l n (notMem_erase i s) hf
    rw [insert_erase hi] at he
    rw [ite_eq_left hi,← he,mulVec_mulVec,no_double,zero_mulVec]
  rw [ite_eq_right hi,insert_pair l n hi hf]

theorem insert_complex (l : List α) (n : ℕ) {i : I} {s : Fock I} (hi : i ∉ s)
    {f : Bool → Signal C α} (hf : Coupled a f (D i)) :
    liftR (pairOp l n f) *ᵥ Birch.col (slab a l D s n) =
      Birch.col (slab a l D (insert i s) n) := by
  rw [Birch.apply_col,insert_pair l n hi hf]

end Grove
end Surface
end Plaquette
