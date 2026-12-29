module

public import Plaquette.Brackets
public import Plaquette.Pauli
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! Charge rotations of the embedded real and imaginary spin
components in either orientation of a square. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
open scoped Matrix.Norms.L2Operator
namespace Lattice
open Tensor Local


theorem count_unit (a b : Bool) :
    lie electrons.mat (unit a b) = (count a - count b) • unit a b := by
  rw [lie,unit,mul_vecMulVec,vecMulVec_mul,← mulVec_transpose,number_sym.eq]
  simp only [atom,number_ket,smul_vecMulVec,vecMulVec_smul,sub_smul]

theorem count_x : lie electrons.mat rx = (2:ℝ) • ry := by
  rw [rx,lie_smul,lie_add,count_unit,count_unit,ry]
  norm_num [count]
  module

theorem count_y : lie electrons.mat ry = (2:ℝ) • rx := by
  rw [ry,lie_smul,lie_sub,count_unit,count_unit,rx]
  norm_num [count]
  module

theorem count_act (t : Bool) (i : Orb) :
    lie electrons.mat (act1 t i) = polarity t • act1 t i := by
  cases t
  · rw [lie,act1,polarity,ite_eq_right Bool.false_ne_true,ite_eq_right Bool.false_ne_true,C,
      bracket (create_shift Fin.val ones _),add_sub_cancel_left]
    rfl
  · rw [lie,act1,polarity,ite_eq_left rfl,ite_eq_left rfl,C,
      bracket (create_shift Fin.val ones _).transpose,add_sub_cancel_left]
    rfl

theorem num_even : Commute parity electrons.mat := by
  rw [Commute,SemiconjBy,electron_diag,parity,diagonal_mul_diagonal,diagonal_mul_diagonal]
  congr 1
  ext i; apply mul_comm

theorem force (p : Bool) : polarity p * polarity p = 1 := by cases p <;> norm_num [polarity]
theorem force' (p : Bool) : polarity p * polarity (!p) = -1 := by cases p <;> norm_num [polarity]


namespace Net
variable {κ I E : Type} [Fintype κ] [DecidableEq κ] [DecidableEq I]
    [Fintype E] (G : Net κ I E)


def east (i : I) := (G.site i).x (G.odd i)
def north (i : I) := (G.site i).y
def up (i : I) := (G.site i).z
def numberAt (i : I) := polarity (G.odd i) • (G.site i).atSite electrons.mat

theorem on_east (i : I) : G.On {i} (G.east i) := (G.on_one i rx_even).scale _
theorem on_north (i : I) : G.On {i} (G.north i) := G.on_one i ry_even
theorem on_up (i : I) : G.On {i} (G.up i) := G.on_one i rz_even
theorem on_num (i : I) : G.On {i} (G.numberAt i) := (G.on_one i num_even).scale _

variable [Fintype I]

def charge := ∑ i, G.numberAt i

theorem local_charge (i : I) (A : Op Orb) :
    lie G.charge ((G.site i).atSite A) =
      polarity (G.odd i) • (G.site i).atSite (lie electrons.mat A) := by
  rw [charge,lie_one i _ (fun j hj =>
    (G.on_num j i (by simpa using hj.symm) A).symm),numberAt,lie_scale,lie_map]

theorem charge_east (i : I) : lie G.charge (G.east i) = (2:ℝ) • G.north i := by
  rw [east,Rep.x,lie_smul,local_charge,count_x,smul_smul,force,one_smul,map_smul]
  rfl

theorem charge_north (i : I) : lie G.charge (G.north i) = (2:ℝ) • G.east i := by
  rw [north,Rep.y,local_charge,count_y,map_smul,smul_comm,east,Rep.x]

theorem charge_plus (i : I) (k : Orb) :
    lie G.charge ((G.site i).atSite (act1 (G.odd i) k)) =
      (G.site i).atSite (act1 (G.odd i) k) := by
  rw [local_charge,count_act,map_smul,smul_smul,force,one_smul]

theorem charge_minus (i : I) (k : Orb) :
    lie G.charge ((G.site i).atSite (act1 (!G.odd i) k)) =
      -(G.site i).atSite (act1 (!G.odd i) k) := by
  rw [local_charge,count_act,map_smul,smul_smul,force',neg_one_smul]

theorem charge_beam (e : E) : lie G.charge (G.T e) = 0 := by
  simp only [T,beam,lie_smul,lie_last,lie_sub,shaft,lie_mul,l,r,p,q,G.charge_plus,
    G.charge_minus,neg_mul,mul_neg,neg_add_cancel,add_neg_cancel,sub_self,sum_const_zero,smul_zero]

theorem charge_ham (g : ℝ) : Commute G.charge (G.ham g) := by
  apply sub_eq_zero.mp
  change lie G.charge _ = _
  have he : lie electrons.mat exactH = 0 := lie_eq_zero (base_comm _ _ _)
  simp only [ham,lie_add,initial,hopping,lie_last,lie_smul,Rep.H,local_charge,
    he,map_zero,smul_zero,sum_const_zero,charge_beam,zero_add]

theorem equal_east (g β : ℝ) (i j : I) :
    G.avg g β (G.east i * G.east j) = -G.avg g β (G.north i * G.north j) :=
  Lie_U1 ((G.charge_ham g).symm.smul_left (-β)) (G.charge_east i) (G.charge_north j)

end Net
end Lattice
end Plaquette
