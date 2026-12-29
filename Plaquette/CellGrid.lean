module

public import Plaquette.CellFace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The matrix of a tensor product in the low basis, including individual spin insertions. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Cellar
open Matrix NormedSpace Tensor Plaquette.Lattice Crown Filter Topology
open scoped Matrix.Norms.L2Operator
variable {ι κ α : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

variable {J : Type} [Fintype J] [DecidableEq J]
open scoped Kronecker

def grid (f : Tag J → Sq Bool) : Double J :=
  of fun x y => ∏ i, f i (bit x i) (bit y i)

omit [DecidableEq J] in
theorem grid_eq (f : Tag J → Sq Bool) :
    grid f = weave (fun i => f (false,i)) ⊗ₖ weave (fun i => f (true,i)) := by
  ext x y
  rw [grid,Matrix.of_apply,Fintype.prod_prod_type,Fintype.prod_bool,mul_comm]
  rfl

theorem grid_tag (i : Tag J) (A : Sq Bool) : grid (post i A) = tag i A := by
  rcases i with ⟨c,i⟩
  rw [grid_eq]
  cases c
  · change _ = atLeaf i A ⊗ₖ (1 : Block J)
    rw [atLeaf_eq]
    simp [post,weave_one];rfl
  change _ = (1 : Block J) ⊗ₖ atLeaf i A
  rw [atLeaf_eq]
  simp [post,weave_one];rfl

theorem squeezed (A : Sq ι) (x y : ι) :
    single x x 1 * A * single y y 1 = A x y • single x y 1 := by
  ext i j
  by_cases hx : x=i
  · subst i
    by_cases hy : y=j
    · subst j
      rw [mul_single_apply_same,single_mul_apply_same]
      simp
    simp [Matrix.mul_apply,single_apply,hy]
  simp [Matrix.mul_apply,single_apply,hx]

namespace Panel
variable (P : Panel J κ)
theorem tensor (f : Tag J → Sq Bool) : P.full.op (grid f) = P.array f := by
  have he (x y : Deck J) :
      P.table.e x x * P.array f * P.table.e y y = grid f x y • P.table.e x y := by
    change P.array (token x x) * P.array f * P.array (token y y) = grid f x y • P.array (token x y)
    rw [P.mult,P.mult,grid,Matrix.of_apply,← P.scale]
    exact congrArg _ (funext fun i => squeezed _ _ _)
  have hv : P.array f = P.full.P * P.array f * P.full.P := by
    rw [full_P]
    change _ = P.array (fun _ => 1) * _ * P.array (fun _ => 1)
    rw [P.mult,P.mult]; simp
  have hh : P.full.op (grid f) = P.full.P * P.full.op (grid f) * P.full.P := by
    rw [P.full.left,P.full.right]
  rw [hh]
  nth_rw 1 [hv]
  simp only [full,Units.P_eq,Finset.sum_mul,Finset.mul_sum]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ =>
    (P.table.extract _ x y).trans (he x y).symm

theorem one_tag (i : Tag J) (A : Sq Bool) :
    P.full.op (tag i A) = (P.cell i).op A * P.full.P := by
  rw [← grid_tag,P.tensor,P.full_P,array,(P.split _ _).left (mem_univ i),
    (P.gate_sep _).left (mem_univ i),← Matrix.mul_assoc,gate,(P.cell i).right]
  simp only [post]
  exact congrArg (_ * ·) (pack_congr fun j hj => by
    rw [ite_eq_right (Ne.symm (mem_erase.mp hj).1)];rfl)

end Panel

end Cellar
end Plaquette
