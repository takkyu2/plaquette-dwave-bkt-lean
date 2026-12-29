module

public import Plaquette.GroveExpand
public import Plaquette.GrovePair
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Single-tag source variation as two fermionic annihilation operators. -/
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

theorem source_atom (l : List α) (n : ℕ) {i : I} {f : Bool → Signal C α}
    (hf : Coupled a f (D i)) (w : I → ℂ) (z : ℂ) :
    source a l D (w + atom i z) n =
      (1 + z • liftR (pairOp l n f)) *ᵥ source a l D w n := by
  let V := fun s => Birch.col (slab a l D s n)
  change ∑ s, mon (w + atom i z) s • V s =
    (1 + z • liftR (pairOp l n f)) *ᵥ ∑ s, mon w s • V s
  rw [add_mulVec,one_mulVec,smul_mulVec,mulVec_sum,Finset.smul_sum]
  simp only [mon_add,add_smul,sum_add_distrib,mulVec_smul]
  congr 1
  have he := sum_insert i (fun s => (z * mon w s) • V (insert i s))
  refine Eq.trans ?_ (he.trans ?_)
  · refine sum_congr rfl fun s _ => ?_
    by_cases hs : i ∈ s
    · rw [ite_eq_left hs,ite_eq_left hs,insert_erase hs]
    rw [ite_eq_right hs,ite_eq_right hs,zero_smul]
  refine sum_congr rfl fun s _ => ?_
  dsimp only [V]
  rw [Birch.apply_col,delete_pair l n s hf,smul_smul]
  by_cases hs : i ∈ s
  · rw [ite_eq_left hs,ite_eq_left hs]
    rw [show Birch.col (0:Paths C (subdivide n l) → ℝ) = 0 from by funext; simp [Birch.col],smul_zero]
  rw [ite_eq_right hs,ite_eq_right hs]

omit [DecidableEq J] in
theorem shift_sum (i : J → I) (w : J → ℂ) (h : I → ℂ)
    (hs : ∀ v : I → ℂ, ∑ x, h x * v x = ∑ j, w j * v (i j)) :
    ∑ j, atom (i j) (w j) = h := by
  funext x
  have he := hs (fun y => if x = y then 1 else 0)
  simpa [atom,Finset.sum_apply] using he.symm

end Grove
end Surface
end Plaquette
