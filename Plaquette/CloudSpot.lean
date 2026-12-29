module

public import Plaquette.CloudSum
public import Plaquette.StellarBox
public import Plaquette.CellCorner
public import Plaquette.Tails
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Module

/-! An electronic spin corner with a maximally mixed output on its complement. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Stellar

open Matrix Tensor Plaquette.Cellar Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
variable {κ I J : Type} [Fintype κ] [DecidableEq κ] [Fintype I] [DecidableEq I]
  [Fintype J] [Nonempty J]

abbrev Spot (κ : Type) [Fintype κ] [DecidableEq κ] := Corner Bool κ
abbrev Choice := Option (Bool × Bool)
def path (M : Spot κ) (b : Bool) : Choice → Sq κ
  | none => M.op (single false b 1)
  | some q => if q.1 = b then (1/2:ℝ) • (1-M.P) else 0
def entry (M : Spot κ) (a b : Bool) :=
  M.op (single a b 1) + if a = b then (1/2:ℝ) • (1-M.P) else 0

theorem read_entry (M : Spot κ) (a b : Bool) :
    ∑ t, (path M a t)ᵀ * path M b t = entry M a b := by
  rw [Fintype.sum_option,Fintype.sum_prod_type]
  have ha := M.proj.compl
  cases a <;> cases b <;>
    simp only [Fintype.sum_bool,entry,path,← Corner.tr,transpose_single,← Corner.mul,
      single_mul_single_same,one_mul,ite_true,Bool.false_eq_true,Bool.true_eq_false,ite_false,
      transpose_zero,transpose_smul,ha.symm.eq,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
      ha.idem,zero_mul,mul_zero] <;> module

def Distinct (M : I → Spot κ) : Prop :=
  ∀ ⦃i j : I⦄, i ≠ j → ∀ A B, Commute ((M i).op A) ((M j).op B)

variable {M : I → Spot κ} (d : Distinct M)
include d

omit [Fintype I] [DecidableEq I] in
theorem paths {i j : I} (h : i ≠ j) (a : Bool) (t : Choice) (Y : Sq Bool) :
    Commute (path (M i) a t) ((M j).op Y) := by
  cases t
  · exact d h _ _
  simp only [path]
  split
  · exact ((Commute.one_left _).sub_left (d h _ _)).smul_left _
  exact Commute.zero_left _

omit [Fintype I] [DecidableEq I] in
theorem mix_path {i j : I} (h : i ≠ j) (a b : Bool) (t u : Choice) :
    Commute (path (M i) a t) (path (M j) b u) := by
  cases u
  · exact paths d h a t _
  rename_i v
  by_cases hv : v.1 = b <;> simp only [path,hv,ite_true,ite_false]
  · exact ((Commute.one_right _).sub_right (paths d h a t _)).smul_right _
  exact Commute.zero_right _

omit [Fintype I] [DecidableEq I] in
theorem path_tr {i j : I} (h : i ≠ j) (a b : Bool) (t u : Choice) :
    Commute (path (M i) a t)ᵀ (path (M j) b u) := by
  suffices ht : Commute (path (M i) a t) (path (M j) b u)ᵀ by
    simpa only [transpose_transpose] using commute_tr ht
  cases u
  · rw [path,← Corner.tr]
    exact paths d h a t _
  rename_i v
  by_cases hv : v.1 = b <;> simp only [path,hv,ite_true,ite_false]
  · rw [transpose_smul,(M j).proj.compl.symm.eq]
    exact ((Commute.one_right _).sub_right (paths d h a t _)).smul_right _
  rw [transpose_zero]
  exact Commute.zero_right _


end Stellar
end Plaquette
