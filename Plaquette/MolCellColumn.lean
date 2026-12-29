module

public import Plaquette.MolGround
public import Plaquette.CellGrid
public import Plaquette.CellPeel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Every physical doublet defines a local matrix corner with even range. -/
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

def row (l : Levels) : Units Bool (Fock Orb) where
  e a b := vecMulVec (Mol.state l a) (Mol.state l b)
  mul a b c d := by
    rw [vecMulVec_mul_vecMulVec,norm_state]
    split <;> simp
  tr _ _ := transpose_vecMulVec ..

def floorOp (l : Levels) := (row l).corner

theorem ground_eq (l : Levels) : (floorOp l).P = low l := by
  rw [floorOp,Units.P_eq,Fintype.sum_bool,add_comm]
  rfl

theorem row_even (l : Levels) (a : Bool) : parity *ᵥ Mol.state l a = Mol.state l a := by
  cases a
  · exact even_s _
  exact even_b _

theorem column_even (l : Levels) (A : Sq Bool) : Commute parity ((floorOp l).op A) := by
  change Commute _ ((row l).extend A)
  rw [Units.formula]
  apply Commute.sum_right
  intro i _
  apply Commute.sum_right
  intro j _
  apply Commute.smul_right
  change parity * vecMulVec _ _ = vecMulVec _ _ * parity
  rw [mul_vecMulVec,vecMulVec_mul,← mulVec_transpose,parity_sym.eq,row_even,row_even]

theorem ground_trace (l : Levels) : (low l).trace = 2 := by
  rw [← ground_eq,floorOp,Units.P_eq,trace_sum]
  change ∑ a, (vecMulVec (Mol.state l a) (Mol.state l a)).trace = _
  change ∑ a, (Mol.state l a ⬝ᵥ Mol.state l a) = _
  simp [norm_state]

def place (S : Rep κ) (l : Levels) : Corner Bool κ where
  op := S.atSite.toLinearMap.comp (floorOp l).op
  mul A B := by simp only [LinearMap.comp_apply,AlgHom.toLinearMap_apply,Corner.mul,map_mul]
  tr A := by simp only [LinearMap.comp_apply,AlgHom.toLinearMap_apply,Corner.tr,S.tr]

structure Back (M : Tag J → Rep κ) : Prop where
  disjoint : ∀ ⦃i j⦄, i ≠ j → Mol.Apart (M i) (M j)
  side : ∀ i, (M i).side = i.1

instance {M : Tag J → Rep κ} : CoeFun (Back M) (fun _ => ∀ ⦃i j⦄, i ≠ j → Mol.Apart (M i) (M j)) :=
  ⟨Back.disjoint⟩

variable {M : Tag J → Rep κ}

def board (hb : Back M) (l : Levels) : Panel J κ where
  cell i := place (M i) l
  apart _ _ h A _ := (hb h).left (column_even l A) _

omit [Fintype J] [DecidableEq J] in
theorem gate_at (hb : Back M) (l : Levels) (i : Tag J) :
    (board hb l).gate i = (M i).atSite (low l) := by
  rw [← ground_eq]
  rfl

end Cellar
end Mol
end Plaquette
