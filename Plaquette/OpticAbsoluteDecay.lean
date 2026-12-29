module

public import Plaquette.OpticMesh
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Decay of the temporal kernel from the high two-electron sector. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Mol
open Matrix Tensor Plaquette.Lattice
open scoped Plaquette.Seven Matrix.Norms.L2Operator
namespace Optic
open Real Seven.Prism
set_option synthInstance.maxSize 4096
variable {m : ℕ} {δ : ℝ}

theorem off_diagonal {ι : Type} [Fintype ι] [DecidableEq ι] {H : Sq ι}
    (h : H.IsSymm) {X : Sq ι} (Y : Sq ι) (hx : Above h X 0.0232) {t : ℝ} (ht : 0 ≤ t) :
    sample H X Y t ≤ (br X X + br Y Y) * Real.exp (-t*0.0232) := by
  rw [sample_price h,parseval h X X,parseval h Y Y]
  simp only [← sum_add_distrib,Finset.sum_mul]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  have hh : 0 ≤ fourier h X i j * fourier h X i j + fourier h Y i j * fourier h Y i j :=
    add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  by_cases g : omega h i j < 0.0232
  · rw [hx _ _ g,zero_mul,zero_mul]
    exact mul_nonneg (by simp [mul_self_nonneg]) (Real.exp_pos _).le
  have hh' : fourier h X i j * fourier h Y i j ≤ fourier h X i j * fourier h X i j +
      fourier h Y i j * fourier h Y i j := by
    nlinarith only [sq_nonneg (fourier h X i j - fourier h Y i j),hh]
  exact (mul_le_mul_of_nonneg_right hh' (Real.exp_pos _).le).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left (le_of_not_gt g) (neg_nonpos.mpr ht))) hh)

theorem shape_decay (l : Levels) {t : ℝ} (ht : 0 ≤ t) :
    |shape l t| ≤ 8 * Real.exp (-t*0.0116) := by
  have he (r : Bool) : shell l r t ≤ 64 * Real.exp (-t*0.0232) :=
    (off_diagonal (clean_of l.data.u).symm (kets l r (false,true))
      (Seven.Prism.high l.data.u r true false) ht).trans
      (mul_le_mul_of_nonneg_right ((add_le_add (kets_size l r true)
        (kets_size l r false)).trans (by norm_num))
        (Real.exp_pos _).le)
  have hh := add_le_add (he false) (he true)
  rw [shell_pair] at hh
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs,mul_pow,← Real.exp_nat_mul,show (2:ℕ)*( -t*0.0116) = -t*0.0232 by norm_num;ring]
  linarith only [hh]

end Optic
end Mol
end Plaquette
