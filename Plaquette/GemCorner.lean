module

public import Plaquette.FabricEnergy
public import Plaquette.CompassGrid
public import Plaquette.RealRate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-! A normalized two-molecule trial state, leaving all four local spin sectors available. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open scoped Plaquette.Seven Matrix.Norms.L2Operator
open Matrix Tensor Plaquette.Lattice
open Mol.Cellar

namespace Gem
open Plaquette.Cellar (Corner pack Separate pack_commute trace_peel tracial)
open Crown
open scoped Kronecker
variable {κ V : Type} [Fintype κ] [DecidableEq κ] [Fintype V]
    {L R : Rep κ} {l : Levels}

theorem peg_mul (l : Levels) (a b c d : Bool) :
    Duo.peg l a b * Duo.peg l c d = if b = c then Duo.peg l a d else 0 := by
  rw [Duo.peg,Duo.peg,vecMulVec_mul_vecMulVec,norm_state]
  split <;> simp [Duo.peg]

def units (h : Apart L R) (l : Levels) : Plaquette.Cellar.Units Labels κ where
  e := Duo.row2 l L R
  tr i j := by
    rw [Duo.row2,Duo.row2,transpose_mul,← L.tr,← R.tr]
    simp only [Duo.peg,transpose_vecMulVec]
    exact (h.left (Duo.peg_even l _ _) _).symm.eq
  mul i j k m := by
    have hv : Commute (L.atSite (Duo.peg l k.1 m.1)) (R.atSite (Duo.peg l i.2 j.2)) :=
      h.left (Duo.peg_even l _ _) _
    simp only [Duo.row2]
    rw [Matrix.mul_assoc,← Matrix.mul_assoc _ (L.atSite _),← hv.eq,
      Matrix.mul_assoc (L.atSite _),← Matrix.mul_assoc,← map_mul,← map_mul,peg_mul,peg_mul]
    by_cases e : j.1 = k.1 <;> by_cases f : j.2 = k.2 <;>
      simp [Prod.ext_iff,e,f]

def cell (h : Apart L R) (l : Levels) : Corner Labels κ := (units h l).corner

theorem as_push (h : Apart L R) (l : Levels) (X : Sq Labels) :
    (cell h l).op X = Duo.push L R l X := rfl

theorem cell_pair (h : Apart L R) (l : Levels) (A B : Sq Bool) :
    (cell h l).op (A ⊗ₖ B) = (place L l).op A * (place R l).op B :=
  Duo.pair_tensor L R l A B

theorem cell_gate (h : Apart L R) (l : Levels) :
    (cell h l).P = Duo.bed2 L R l := by
  rw [cell,Plaquette.Cellar.Units.P_eq,Duo.bed2_eq]
  rfl

def amp (x : Labels) : ℝ := if x.1 = x.2 then 0.4 else Real.sqrt 0.34
def purePair := vecMulVec amp amp
def cost (A B : Sq Bool) := amp ⬝ᵥ ((A ⊗ₖ B) *ᵥ amp)
def choose (L R : Rep κ) (l : Levels) := Duo.push L R l purePair

theorem normal : amp ⬝ᵥ amp = 1 := by
  simp only [dotProduct,Fintype.sum_prod_type,Fintype.sum_bool,amp,ite_true,ite_false,
    Bool.true_eq_false,Bool.false_eq_true,Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 0.34)]
  norm_num

theorem pure : Projection purePair := by
  constructor
  · exact transpose_vecMulVec ..
  rw [purePair,vecMulVec_mul_vecMulVec,normal,one_smul]

theorem choice (h : Apart L R) (l : Levels) : Projection (choose L R l) := by
  change Projection ((cell h l).op purePair)
  constructor
  · rw [IsSymm,← Corner.tr,pure.symm.eq]
  rw [← Corner.mul,pure.idem]

theorem average (h : Apart L R) (l : Levels) (A B : Sq Bool) :
    choose L R l * ((place L l).op A * (place R l).op B) * choose L R l =
      cost A B • choose L R l := by
  rw [← cell_pair h,choose,← as_push h,← Corner.mul,← Corner.mul]
  rw [purePair,Matrix.mul_assoc,mul_vecMulVec,vecMulVec_mul_vecMulVec,vecMulVec_smul,
    map_smul]
  rfl

end Gem
end Mol
end Plaquette
