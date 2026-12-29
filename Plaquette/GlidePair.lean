module

public import Plaquette.Glide
public import Plaquette.Farther
public import Plaquette.Restore
public import Plaquette.EnergyTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! Moving a physical d-wave singlet under the exact crystal symmetry. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
open scoped Matrix.Norms.L2Operator
namespace Crystal
open Tensor Local Plaquette.Lattice Mirror
set_option synthInstance.maxSize 4096


variable {n d M : ℕ}


theorem relocate_double {ι : Type} [Fintype ι] [DecidableEq ι] (r : Signs ι) (e : ι ≃ ι)
    {i j : ι} (h : r.val i = r.val j) :
    relocate r e (create order i * create order j) =
      -(create order (e i) * create order (e j))ᵀ := by
  have ht := congrArg Matrix.transpose (car_pp order order_injective (e j) (e i))
  rw [transpose_add,transpose_mul,transpose_mul,transpose_zero] at ht
  rw [map_mul,relocate_up,relocate_up,Matrix.smul_mul,Matrix.mul_smul,smul_smul,h,r.sq,
    one_smul,transpose_mul]
  exact eq_neg_of_add_eq_zero_left ht

variable (a : Fin n)

theorem moved_pair (x : Grid n d) (j : Fin M) :
    relocate (modulate _ a d) (moved _ a d) (pair x j) = -(pair (step a x) j)ᵀ := by
  have hh (v w : Tile M) : (modulate (Tile M) a d).val (x,v) =
      (modulate (Tile M) a d).val (x,w) := rfl
  simp only [pair,D,singlet,map_smul,map_sum,map_add,fun v w =>
    relocate_double _ (moved _ a d) (hh v w),moved_at,transpose_smul,transpose_sum,
    transpose_add,← neg_add,smul_neg,sum_neg_distrib]

theorem moved_D (x : Grid n d) :
    relocate (modulate _ a d) (moved _ a d) (totalPair M x) = -(totalPair M (step a x))ᵀ := by
  simp only [totalPair,map_smul,map_sum,moved_pair,transpose_smul,transpose_sum,
    sum_neg_distrib,smul_neg]

theorem moved_distrib (g β : ℝ) (A : Op (Full n d M)) :
    distribution n d M g β (relocate (modulate _ a d) (moved _ a d) A) =
      distribution n d M g β A := by
  have he := relocate_avg (modulate _ a d) (moved _ a d) A ((-β) • generator n d M g)
  rw [map_smul,generator,moved_plain a _ g (distinct _ _)] at he
  exact he

variable {x y : Grid n d}

theorem D_far (h : x ≠ y) (v : Tile M) :
    Commute (totalPair M x) (create order (y,v))ᵀ := by
  have hh (w : Tile M) := (isolatedTr order_injective
    (show (y,v) ≠ (x,w) from fun he => h (congrArg Prod.fst he).symm)).1
  unfold totalPair pair D singlet
  apply Commute.smul_left
  refine Commute.sum_left _ _ _ fun i _ => ?_
  apply Commute.smul_left
  exact Commute.sum_left _ _ _ fun j _ =>
    (((hh _).comm (hh _)).add_left ((hh _).comm (hh _))).smul_left _

theorem total_comm (h : x ≠ y) : Commute (totalPair M x) (totalPair M y)ᵀ := by
  have hh := D_far (M := M) h
  conv_rhs => simp only [totalPair,pair,D,singlet,transpose_sum,transpose_smul,
    transpose_add,transpose_mul]
  apply Commute.smul_right
  refine Commute.sum_right _ _ _ fun i _ => ?_
  apply Commute.smul_right
  exact Commute.sum_right _ _ _ fun j _ =>
    (((hh _).mul_right (hh _)).add_right ((hh _).mul_right (hh _))).smul_right _

theorem shift_pair (hd : 0 < d) (hn : 64 + 2*n ≤ 70) (g β : ℝ) (h : x ≠ y) :
    dCorr g β (step a x) (step a y) = dCorr g β x y := by
  have hs : step a y ≠ step a x := (advance a d).injective.ne h.symm
  have ht := (distribution_law hd hn g β).tr (totalPair 64 (step a x) * (totalPair 64 (step a y))ᵀ)
  rw [transpose_mul,transpose_transpose] at ht
  rw [dCorr,dCorr,← moved_distrib a g β (totalPair 64 x * _),map_mul (relocate _ _),relocate_tr,
    moved_D,moved_D,transpose_neg,transpose_transpose,neg_mul_neg,(total_comm hs).symm.eq,ht]

end Crystal
end Plaquette
