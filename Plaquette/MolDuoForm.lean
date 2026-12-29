module

public import Plaquette.MolDuoResolve
public import Plaquette.DuoForm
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
namespace Mol
open scoped Plaquette.Seven
open Plaquette.Cellar

namespace Cellar
open Matrix NormedSpace Tensor Plaquette.Lattice Crown Filter Topology
open scoped Matrix.Norms.L2Operator
variable {ι κ α : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

variable {J : Type} [Fintype J] [DecidableEq J]
open scoped Kronecker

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

def piece (L R : Rep κ) (l : Levels) (A B : Sq Bool) :=
  (place L l).op A * (place R l).op B

def link (L R : Rep κ) (l : Levels) (_U _d : ℝ) :=
  push L R l (matrix l (between L R))

theorem link_eq (L R : Rep κ) (l : Levels) (U d : ℝ) :
    link L R l U d = offset l (between L R) • piece L R l 1 1 +
      Zw l (between L R) • piece L R l axial axial
      - (Jw l (between L R)/2) • (piece L R l up down + piece L R l down up) := by
  simp only [link,matrix,Plaquette.Cellar.Duo.pauli,zero_smul,add_zero,map_add,map_smul,map_sub,
    pair_tensor,piece]

theorem placed_one (L : Rep κ) (l : Levels) : (place L l).op 1 = L.atSite (Mol.low l) := by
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
end Mol
end Plaquette
