module

public import Plaquette.OpticSpectrum
public import Plaquette.MolRates
public import Plaquette.SignedAngle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Exact square of the two-field amplitude as the two physical off-diagonal exchanges. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open Matrix Tensor Plaquette.Lattice
open scoped Plaquette.Seven Matrix.Norms.L2Operator
namespace Optic
open Real
set_option synthInstance.maxSize 4096

open Seven.Prism
def localK (l : Levels) := base l l.U l.d
def wait (l : Levels) (t : ℝ) := Time.heat (localK l) t
def channel (l : Levels) (t : ℝ) (a : Bool) :=
  read (sUnit l) (bUnit l) (wait l t) (a,2)
def shape (l : Levels) (t : ℝ) := -(channel l t false + channel l t true)

theorem wait_function (l : Levels) (t : ℝ) : FunctionOf (localK l) (wait l t) where
  commute B h := ((show Commute _ _ from h).smul_left (-t)).exp_left.eq
  fixed s h := by rw [wait,Time.heat,Signed.push_exp,map_smul,h]
  symm := by rw [IsSymm,wait,Time.heat_tr,localK,(Mol.sym l l.U l.d).eq]

def shell (l : Levels) (r : Bool) : ℝ → ℝ :=
  sample (localK l) (kets l r (true,false)) (kets l r (false,true))

theorem shell_eval (l : Levels) (r : Bool) (t : ℝ) :
    shell l r t = tunnel r (read (sUnit l) (bUnit l) (wait l t)) :=
  crossing_three l.data.u (wait_function l t) r

theorem shell_pair (l : Levels) (t : ℝ) :
    shell l false t + shell l true t = 2 * shape l t ^ 2 := by
  rw [shell_eval,shell_eval]
  simp only [tunnel,Bool.false_eq_true,ite_false,ite_true,shape,channel]
  ring

theorem read_one (l : Levels) (m : Mark) :
    |read (sUnit l) (bUnit l) 1 m| ≤ 2 := by
  rw [Seven.Prism.read,formW,one_mulVec,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith only [(ket_size l.data.u m).abs (ket_size l.data.u (mate m)) (by norm_num) (by norm_num)]

theorem opposed_bound {D : Reading} (h : ∀ m, |D m| ≤ 2) (r : Bool) :
    opposed r D ≤ 32 := by
  have hh (i j) : D i * D j ≤ 4 := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact (mul_le_mul (h i) (h j) (abs_nonneg _) (by norm_num)).trans (by norm_num)
  cases r
  · simp only [opposed,Bool.false_eq_true,ite_false]
    linarith only [hh (false,0) (true,0),hh (false,1) (true,1)]
  simp only [opposed,ite_true,sq]
  linarith only [hh (false,0) (false,0),hh (false,1) (false,1),hh (true,0) (true,0),
    hh (true,1) (true,1)]

theorem kets_size (l : Levels) (r a : Bool) : br (kets l r (a,!a)) (kets l r (a,!a)) ≤ 32 := by
  have he := diagonal_three l.data.u (FunctionOf.one _) r a (!a)
  have hn : a ≠ !a := by cases a <;> decide
  rw [Seven.Prism.cost,act,one_mul,transpose_one,mul_one,ite_eq_right hn] at he
  exact he.trans_le (opposed_bound (read_one l) r)

end Optic
end Mol
end Plaquette
