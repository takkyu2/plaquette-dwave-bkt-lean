module

public import Plaquette.Source
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Use the left number to separate hopping directions. Products of
two densities then suffice for the moments of interest. -/

@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Local
open Tensor

def duet (x y : Vec) := ∑ i, du i x y

theorem source_dir (x y : Vec) : source x y = duet x y - (duet y x)ᵀ := by
  simp only [source,duet,sum_sub_distrib,transpose_sum,du,ud,transpose_vecMulVec]

theorem left_number {n : ℝ} {x : Vec} (hx : electrons.mat *ᵥ x = n • x) (y : Vec) :
    electrons.mat * duet x y = (n-1) • duet x y := by
  simp only [duet,du,Matrix.mul_sum,mul_vecMulVec,lowerN hx,smul_vecMulVec,Finset.smul_sum]

theorem right_number {n : ℝ} {y : Vec} (hy : electrons.mat *ᵥ y = n • y) (x : Vec) :
    electrons.mat * (duet x y)ᵀ = (n+1) • (duet x y)ᵀ := by
  simp only [duet,du,transpose_sum,transpose_vecMulVec,Matrix.mul_sum,mul_vecMulVec,
    raise hy,smul_vecMulVec,Finset.smul_sum]

theorem left_orth {X Y : Two} {n m : ℝ}
    (hx : electrons.mat * X = n • X) (hy : electrons.mat * Y = m • Y)
    (hne : n ≠ m) : br X Y = 0 := by
  have e : n * br X Y = m * br X Y := by
    rw [← br_smul,← smul_br,← hx,← hy,br,br,transpose_mul,number_sym.eq,Matrix.mul_assoc]
  by_contra hh
  exact hne (mul_right_cancel₀ hh e)

theorem dir_norm {x : Vec} {n : ℝ} (hx : electrons.mat *ᵥ x = n • x) (y : Vec) :
    br (source x y) (source x y) = br (duet x y) (duet x y) + br (duet y x) (duet y x) := by
  rw [source_dir,br_sub,sub_br,sub_br,br_swap,br_comm (duet y x)ᵀ,
    left_orth (left_number hx _) (right_number hx _) (by linarith)]
  ring

theorem countS (l : Levels) : electrons.mat *ᵥ sVec l = (2:ℝ) • sVec l := by
  simpa only [Int.cast_ofNat,sVec,bVec] using atCharge_action sn_ok l.a l.c

theorem countB (l : Levels) : electrons.mat *ᵥ bVec l = (4:ℝ) • bVec l := by
  simpa only [Int.cast_ofNat,sVec,bVec] using atCharge_action bn_ok l.p l.r

theorem dir_cross (l : Levels) :
    br (source (sVec l) (bVec l)) (source (sVec l) (bVec l))ᵀ =
      br (duet (bVec l) (sVec l)) (duet (bVec l) (sVec l))ᵀ := by
  rw [source_dir,transpose_sub,transpose_transpose,br_sub,sub_br,sub_br,br_swap,
    br_comm (duet (bVec l) (sVec l))ᵀ,
    left_orth (left_number (countS l) _) (right_number (countB l) _) (by norm_num),
    left_orth (left_number (countS l) _) (left_number (countB l) _) (by norm_num),
    left_orth (left_number (countB l) _) (left_number (countS l) _) (by norm_num)]
  ring

theorem bare_comm (U d : ℝ) : electrons.mat * bare U d = bare U d * electrons.mat := by
  have he := base_comm ⟨0,0,0,0,0,0⟩ U d
  simpa [base,shifted,localH,mu,bottom] using he

theorem left_energy {X : Two} {n : ℝ} (hx : electrons.mat * X = n • X) (U d : ℝ) :
    electrons.mat * joint (bare U d) X = n • joint (bare U d) X := by
  rw [joint,Matrix.mul_add,← Matrix.mul_assoc,bare_comm,Matrix.mul_assoc,hx,
    ← Matrix.mul_assoc,hx,Matrix.mul_smul,Matrix.smul_mul,smul_add]

theorem dir_energy {x : Vec} {n : ℝ} (hx : electrons.mat *ᵥ x = n • x) (U d : ℝ) :
    br (source x x) (joint (bare U d) (source x x)) =
      2 * br (duet x x) (joint (bare U d) (duet x x)) := by
  rw [source_dir,joint_sub,br_sub,sub_br,sub_br,
    left_orth (left_number hx _) (left_energy (right_number hx _) _ _) (by linarith),
    left_orth (right_number hx _) (left_energy (left_number hx _) _ _) (by linarith),
    joint_swap,br_swap]
  ring

theorem duet_norm (x y : Vec) : br (duet x y) (duet x y) =
    ∑ i, ∑ j, (((C i)ᵀ *ᵥ x) ⬝ᵥ ((C j)ᵀ *ᵥ x)) * ((C i *ᵥ y) ⬝ᵥ (C j *ᵥ y)) := by
  simp only [duet,br_sum]
  simp only [sum_br,du,br_tensor]

theorem duet_cross (x y : Vec) : br (duet x y) (duet x y)ᵀ =
    ∑ i, ∑ j, ((C j *ᵥ y) ⬝ᵥ ((C i)ᵀ *ᵥ x)) * ((C i *ᵥ y) ⬝ᵥ ((C j)ᵀ *ᵥ x)) := by
  simp only [duet,br_sum]
  simp only [transpose_sum,sum_br,du,transpose_vecMulVec,br_tensor]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [dotProduct_comm]

theorem duet_energy (A : Op Orb) (x y : Vec) :
    br (duet x y) (joint A (duet x y)) =
    (∑ i, ∑ j, (((C i)ᵀ *ᵥ x) ⬝ᵥ (A *ᵥ ((C j)ᵀ *ᵥ x))) * ((C i *ᵥ y) ⬝ᵥ (C j *ᵥ y))) +
    (∑ i, ∑ j, (((C i)ᵀ *ᵥ x) ⬝ᵥ ((C j)ᵀ *ᵥ x)) * ((C i *ᵥ y) ⬝ᵥ (A *ᵥ (C j *ᵥ y)))) := by
  simp only [duet,br_sum]
  simp only [joint_sum,sum_br,du,joint_rank,add_br,br_tensor,sum_add_distrib]

end Local
end Plaquette
