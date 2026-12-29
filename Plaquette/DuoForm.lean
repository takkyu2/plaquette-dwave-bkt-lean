module

public import Plaquette.DuoResolve
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Pauli expansion of the second-order operator, retaining its sign and full scalar. -/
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

namespace Duo
variable {L R D F : Rep κ} {v w : Labels} {g β b γ : ℝ}

theorem placed (L : Rep κ) (l : Levels) (A : Sq Bool) :
    (place L l).op A = ∑ i, ∑ j, A i j • L.atSite (peg l i j) := by
  change L.atSite ((row l).extend A) = _
  simp only [Units.formula,map_sum,map_smul]
  rfl

theorem pair_tensor (L R : Rep κ) (l : Levels) (A B : Sq Bool) :
    push L R l (A ⊗ₖ B) = (place L l).op A * (place R l).op B := by
  rw [push_sum,placed,placed]
  simp only [Fintype.sum_prod_type,kroneckerMap_apply,row2,Finset.sum_mul]
  simp only [Finset.mul_sum,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  simp only [mul_comm (B _ _) (A _ _)]

theorem pauli (c j z f : ℝ) :
    spinLink c j z f = c • ((1 : Sq Bool) ⊗ₖ (1 : Sq Bool)) +
      z • (axial ⊗ₖ axial) + f • (axial ⊗ₖ (1 : Sq Bool) + (1 : Sq Bool) ⊗ₖ axial)
      - (j/2) • (up ⊗ₖ down + down ⊗ₖ up) := by
  ext ⟨a,b⟩ ⟨x,y⟩
  cases a <;> cases b <;> cases x <;> cases y <;>
    norm_num [spinLink,sz,Local.count,Local.transverse,sp,axial,Crown.up,Crown.down,poleBit,one_apply,
      diagonal_apply,single_apply,kroneckerMap_apply] <;> ring

def piece (L R : Rep κ) (l : Levels) (A B : Sq Bool) :=
  (place L l).op A * (place R l).op B

def link (L R : Rep κ) (l : Levels) (U d : ℝ) :=
  push L R l (spinLink (Local.constant l U d) (Local.J l U d) (anis l U d) (Local.bias l U d))

theorem link_eq (L R : Rep κ) (l : Levels) (U d : ℝ) :
    link L R l U d = Local.constant l U d • piece L R l 1 1 +
      anis l U d • piece L R l axial axial +
      Local.bias l U d • (piece L R l axial 1 + piece L R l 1 axial)
      - (Local.J l U d/2) • (piece L R l up down + piece L R l down up) := by
  simp only [link,pauli,map_add,map_smul,map_sub,pair_tensor,piece]

theorem placed_one (L : Rep κ) (l : Levels) : (place L l).op 1 = L.atSite (Local.low l) := by
  rw [← ground_eq]
  rfl

theorem place_comm (h : Apart L R) (l : Levels) (A B : Sq Bool) :
    Commute ((place L l).op A) ((place R l).op B) :=
  h.left (column_even l A) _

theorem link_sym (h : Apart L R) (l : Levels) (U d : ℝ) : (link L R l U d).IsSymm := by
  have tr (A B : Sq Bool) : (piece L R l A B)ᵀ = piece L R l Aᵀ Bᵀ := by
    rw [piece,piece,transpose_mul,← Corner.tr,← Corner.tr,(place_comm h l _ _).eq]
  simp only [link_eq,IsSymm,transpose_add,transpose_sub,transpose_smul,tr,up_tr,down_tr,axial_tr,
    transpose_one,add_comm (piece L R l down up)]

end Duo

end Cellar
end Plaquette
