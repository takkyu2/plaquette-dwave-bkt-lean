module

public import Plaquette.CellPunch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The compressed electronic source polynomial is exactly its spin counterpart. -/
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

open Local
variable {l : Levels} {d U : ℝ}

variable {M : Tag J → Rep κ} {i j : Tag J} {A B : Op Orb} {X Y : Sq κ}

def ampD (l : Levels) (r : ℝ) := m0 l * r
def insertD (p : ℕ) (l : Levels) (r : ℝ) (M : Tag J → Rep κ) (f : ℕ → Tag J) :=
  bouquet p (sourceAt M f) (ampD l r)

variable {r t q w γ : ℝ} {p : ℕ} {f : ℕ → Tag J}

theorem ampD_min (hl : Matches l U d) (hr : Setting t q w r γ) :
    1/12 < ampD l r := by
  unfold ampD
  nlinarith [hr.radial,hl.lower_overlap]

omit [Fintype J] [DecidableEq J] in
theorem insertD_norm [Nonempty κ] (hl : Matches l U d) (hr : Setting t q w r γ)
    (p : ℕ) (M : Tag J → Rep κ) (f : ℕ → Tag J) :
    ‖insertD p l r M f‖ ≤ 36^p := by
  have hh := ampD_min hl hr
  rw [show (36:ℝ)=3*12 by norm_num]
  exact bouquet_norm _ (by linarith : 0 < ampD l r) (by norm_num) (fun i b =>
    (source_cost (M (f i)) b).trans (by linarith))

theorem insertD_inside (hb : Back M) (hl : Matches l U d) (r : ℝ) (hf : Fresh f p) :
    let E := (board hb l).full
    E.P * insertD p l r M f * E.P = E.op (bouquet p (inkAt f) r) := by
  simp only [insertD,bouquet,Finset.mul_sum,Finset.sum_mul,map_sum,Matrix.mul_smul,
    Matrix.smul_mul,map_smul,ribbon]
  refine sum_congr rfl fun j hj => ?_
  rw [stack_inside hb l _ hf ((mem_strings _).mp hj),smul_smul,← mul_pow,ampD,
    _root_.mul_inv_rev,mul_assoc,inv_mul_cancel₀ (by linarith [hl.lower_overlap] : m0 l ≠ 0),
    mul_one]

end Cellar
end Plaquette
