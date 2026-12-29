module

public import Plaquette.Parity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-! Identical-vertex hopping between two ordered copies of a square.
The right creation carries left fermion parity. -/

@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Local
open Tensor

abbrev Two := Sq (Fock Orb)

def leftC (i : Orb) (X : Two) := C i * X
def leftD (i : Orb) (X : Two) := (C i)ᵀ * X
def rightC (i : Orb) (X : Two) := act parity (C i) X
def rightD (i : Orb) (X : Two) := act parity (C i)ᵀ X

theorem right_adjoint (i : Orb) (X Y : Two) : br (rightC i X) Y = br X (rightD i Y) := by
  rw [rightC,rightD,act_adj,parity_sym.eq]

theorem left_adjoint (i : Orb) (X Y : Two) : br (leftC i X) Y = br X (leftD i Y) := by
  rw [leftC,leftD,br,br,transpose_mul,Matrix.mul_assoc]

theorem cross_pp (i j : Orb) (X : Two) :
    rightC i (leftC j X) = -leftC j (rightC i X) := by
  simp only [rightC,leftC,act,← Matrix.mul_assoc,parity_C,neg_mul]

theorem cross_pm (i j : Orb) (X : Two) :
    rightC i (leftD j X) = -leftD j (rightC i X) := by
  simp only [rightC,leftD,act,← Matrix.mul_assoc,parity_D,neg_mul]

theorem right_pair (i j : Orb) (X : Two) :
    rightC i (rightD j X) = X * (hop Fin.val i j)ᵀ := by
  rw [rightC,rightD,act_comp,parity_sq,act,one_mul]
  rfl

def transfer (X : Two) :=
  - ∑ i, (leftC i (rightD i X) + rightC i (leftD i X))

theorem transfer_adj (X Y : Two) : br (transfer X) Y = br X (transfer Y) := by
  rw [transfer,transfer,← neg_one_smul ℝ (∑ i, _),← neg_one_smul ℝ (∑ i, _),
    br_smul,smul_br,br_sum,sum_br]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [br_add,add_br,left_adjoint,right_adjoint,br_comm (rightD i X),
    br_comm (leftD i X),← right_adjoint,← left_adjoint,br_comm X,br_comm X,add_comm]

def du (i : Orb) (x y : Vec) := vecMulVec ((C i)ᵀ *ᵥ x) (C i *ᵥ y)
def ud (i : Orb) (x y : Vec) := vecMulVec (C i *ᵥ x) ((C i)ᵀ *ᵥ y)
def source (x y : Vec) := ∑ i, (du i x y - ud i x y)

theorem transfer_even {x : Vec} (hx : parity *ᵥ x = x) (y : Vec) :
    transfer (vecMulVec x y) = source x y := by
  rw [transfer,← sum_neg_distrib,source]
  refine sum_congr rfl fun i _ => ?_
  rw [cross_pm,rightC,rightD,act_rank,act_rank,hx,leftC,leftD,mul_vecMulVec,mul_vecMulVec,du,ud]
  abel

theorem source_swap (x y : Vec) : source y x = -(source x y)ᵀ := by
  simp only [source,transpose_sum,transpose_sub,du,ud,transpose_vecMulVec,
    ← sum_neg_distrib,neg_sub]

theorem source_smul (a b : ℝ) (x y : Vec) :
    source (a • x) (b • y) = (a*b) • source x y := by
  simp only [source,du,ud,mulVec_smul,smul_vecMulVec,vecMulVec_smul,
    smul_smul,smul_sub,Finset.smul_sum,mul_comm a b]

theorem rank_charge {x y : Vec} {m n : ℝ}
    (hx : electrons.mat *ᵥ x = m • x) (hy : electrons.mat *ᵥ y = n • y) :
    joint electrons.mat (vecMulVec x y) = (m+n) • vecMulVec x y := by
  rw [joint_rank,hx,hy,smul_vecMulVec,vecMulVec_smul,add_smul]

theorem source_charge {x y : Vec} {m n : ℝ}
    (hx : electrons.mat *ᵥ x = m • x) (hy : electrons.mat *ᵥ y = n • y) :
    joint electrons.mat (source x y) = (m+n) • source x y := by
  rw [source,joint_sum,Finset.smul_sum]
  exact sum_congr rfl fun i _ => by
    rw [joint_sub,du,ud,rank_charge (lowerN hx _) (raise hy _),
      rank_charge (raise hx _) (lowerN hy _),show m-1+(n+1) = m+n by ring,
      show m+1+(n-1) = m+n by ring,smul_sub]

theorem two_comm (l : Levels) (U d : ℝ) (X : Two) :
    joint (base l U d) (joint electrons.mat X) =
      joint electrons.mat (joint (base l U d) X) := by
  simp only [joint,Matrix.mul_add,Matrix.add_mul,← Matrix.mul_assoc,base_comm]
  have e := congrArg Matrix.transpose (base_comm l U d)
  rw [transpose_mul,transpose_mul] at e
  rw [Matrix.mul_assoc X (base l U d)ᵀ,Matrix.mul_assoc X electrons.matᵀ,e]
  abel

theorem resol_charge {l : Levels} {U d c n m : ℝ} {X Y : Two}
    (hx : joint electrons.mat X = n • X) (hy : joint electrons.mat Y = m • Y)
    (hne : n ≠ m) (ex : Above (sym l U d) X c)
    (ey : Above (sym l U d) Y c) (hc : 0 < c) :
    resol (sym l U d) X Y = 0 := by
  let h := sym l U d
  have e : n * resol h X Y = m * resol h X Y := by
    rw [resol,← br_smul,← hx,joint_adj number_sym]
    have t (Z : Two) : br X Z = br (green h X) (joint (base l U d) Z) := by
      rw [← joint_adj h,ex.solve hc]
    rw [t,t (green h Y),two_comm,ey.solve hc,hy,smul_br]
  by_contra hw
  exact hne (mul_right_cancel₀ hw e)

end Local
end Plaquette
