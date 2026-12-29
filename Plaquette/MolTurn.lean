module

public import Plaquette.MolBonds
public import Plaquette.MolRates
public import Plaquette.CellTotal
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! An internal edge of the complete molecular graph, including its share of the field and diagonal correction. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open scoped Plaquette.Seven
open Tensor Matrix

namespace Cellar
open Crown
open Crown.Twins (Mix oven oven_sym)
variable {J : Type} [Fintype J] [DecidableEq J]


def factorX (o : Bool) (t : ℝ) (q : Mix) := t * (if o then 1+q.j else 1-q.j)
def factorZ (o : Bool) (t : ℝ) (q : Mix) := t * (if o then q.v+q.w else q.v-q.w)
def selfTerm (t : ℝ) (q : Mix) := factorX false t q/2 - factorZ false t q/4
def slope (J : Type) [Fintype J] (t : ℝ) (q : Mix) (γ : ℝ) :=
  population J * (t*(1+q.v)*γ) / (population J - 1)
def shiftCost (J : Type) [Fintype J] (t : ℝ) (q : Mix) (γ : ℝ) :=
  (selfTerm t q - population J * (t*(1+q.v)*γ^2)) / (population J - 1)

def bare (i j : Tag J) (t : ℝ) (q : Mix) :=
  (factorX (orient i.1 j.1) t q/2) • (tag i up * tag j down + tag i down * tag j up) -
  factorZ (orient i.1 j.1) t q • (tag i axial * tag j axial)
def turn (i j : Tag J) (t : ℝ) (q : Mix) (γ : ℝ) :=
  bare i j t q + slope J t q γ • (tag i axial + tag j axial) +
    shiftCost J t q γ • (1:Double J)

theorem labels_apart {i j : Tag J} (h : i ≠ j) (A B : Sq Bool) :
    Commute (tag i A) (tag j B) := by
  rcases i with ⟨a,i⟩
  rcases j with ⟨b,j⟩
  cases a <;> cases b
  · exact (atLeaf_far (show i ≠ j by intro e;subst j;exact h rfl) A B).map (wing false)
  · exact wing_comm ..
  · exact (wing_comm ..).symm
  · exact (atLeaf_far (show i ≠ j by intro e;subst j;exact h rfl) A B).map (wing true)

theorem turn_comm (i j : Tag J) (t : ℝ) (q : Mix) (γ : ℝ) :
    turn i j t q γ = turn j i t q γ := by
  by_cases h : i = j
  · rw [h]
  have e : orient i.1 j.1 = orient j.1 i.1 := by unfold orient;cases i.1 <;> cases j.1 <;> rfl
  rw [turn,turn,bare,bare,e,(labels_apart h up down).eq,(labels_apart h down up).eq,
    (labels_apart h axial axial).eq,add_comm (tag j down * tag i up),add_comm (tag i axial)]

theorem bare_self (i : Tag J) (t : ℝ) (q : Mix) :
    bare i i t q = selfTerm t q • (1:Double J) := by
  have e : orient i.1 i.1 = false := by unfold orient;cases i.1 <;> rfl
  have k : up * down + down * up = 1 := by
    ext a b
    cases a <;> cases b <;>
      norm_num [up,down,Matrix.mul_apply,Fintype.sum_bool,Matrix.single_apply,one_apply]
  rw [bare,e]
  simp only [tag,← map_mul,← map_add,k,Twins.axial_square,map_one,map_smul]
  unfold selfTerm
  module
end Cellar

end Mol
end Plaquette
