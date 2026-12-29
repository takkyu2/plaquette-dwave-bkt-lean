module

public import Plaquette.PrismScalar
public import Plaquette.PrismIdentity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! A four-term identity and a Gram bound for its remainder. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Seven
open Tensor Matrix
namespace Prism


namespace Clean
variable {K : Op Orb} (p : Clean K)
def price (X Y : Op Orb) (i : Fin 5) := br X (act (weight p i) (weight p i) Y)

theorem charge (X Y : Op Orb) (i : Fin 5) :
    p.price X Y i = br (act (leftMap p i) (leftMap p i) X)
      (act (rightMap p i) (rightMap p i) Y) := by
  rw [act_adj,act_comp];rfl

variable {X Y : Op Orb} {c : ℝ} (x : Above p.symm X c) (y : Above p.symm Y c)
    (h : 0 < c)
include x y h

theorem four :
    resol p.symm X Y = combine (p.price X Y) +
    resol p.symm (act p.both p.both X) (act p.both p.both Y) := by
  have a : (0:ℝ) < 0.0192 := by norm_num
  have b : (0:ℝ) < 0.81 := by norm_num
  rw [p.split_two a x y h,p.split_two b (p.carry a x) (p.carry a y) h,combine]
  rw [charge,charge,charge,charge]
  have w : act 1 1 X = X := by rw [act,one_mul,transpose_one,mul_one]
  norm_num [leftMap,rightMap,both,RA,RB,TA,TB,act_comp,w,add_assoc]

theorem bracket :
    2*c * |resol p.symm X Y - combine (p.price X Y)| ≤
      p.price X X 4 + p.price Y Y 4 := by
  rw [four p x y h,add_sub_cancel_left,p.charge X X 4,p.charge Y Y 4]
  let M := act p.both p.both X
  let N := act p.both p.both Y
  have k (Z : Op Orb) (z : Above p.symm Z c) : Above p.symm (act p.both p.both Z) c := by
    unfold both
    rw [← act_comp]
    apply p.carry
    exact p.carry _ z
  have i := (k X x).bound h
  have j := (k Y y).bound h
  have s := resol_nonneg p.levels (M-N)
  have t := resol_nonneg p.levels (M+N)
  rw [resol_sub,sub_resol,sub_resol,resol_swap _ N M] at s
  rw [resol_add,add_resol,add_resol,resol_swap _ N M] at t
  change 2*c*|resol p.symm M N| ≤ br M M + br N N
  change c * resol p.symm M M ≤ br M M at i
  change c * resol p.symm N N ≤ br N N at j
  rcases le_total 0 (resol p.symm M N) with a|a
  · rw [abs_of_nonneg a]
    linarith only [i,j,mul_nonneg h.le s]
  · rw [abs_of_nonpos a]
    linarith only [i,j,mul_nonneg h.le t]

end Clean

end Prism

end Seven
end Plaquette
