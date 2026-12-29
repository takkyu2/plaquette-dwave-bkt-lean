module

public import Plaquette.OpticTriangle
public import Plaquette.TwoPoint
public import Plaquette.SevenWord
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Exact mode expansion for the finite triangular rule on the two-electron heat matrix. -/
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

variable {m : ℕ} {δ : ℝ}

theorem triangle_add (m : ℕ) (δ : ℝ) (f g : ℝ → ℝ) :
    triangle m δ (fun t => f t+g t) = triangle m δ f + triangle m δ g := by
  simp only [triangle,Surface.sumsOver,sum_add_distrib,mul_add,add_div]

theorem triangle_scale (m : ℕ) (δ c : ℝ) (f : ℝ → ℝ) :
    triangle m δ (fun t => c*f t) = c*triangle m δ f := by
  simp only [triangle,Surface.sumsOver,← mul_sum];ring

theorem triangle_sum {I : Type} [Fintype I] (m : ℕ) (δ : ℝ) (f : ℝ → I → ℝ) :
    triangle m δ (fun t => ∑ i, f t i) = ∑ i, triangle m δ (fun t => f t i) := by
  simp only [triangle,Surface.sumsOver,← sum_div,← mul_sum]
  rw [sum_comm (s:=univ)]
  simp only [sum_comm (t:=univ)]

variable {ι : Type} [Fintype ι] [DecidableEq ι] {H : Sq ι} (h : H.IsSymm)

def sample (H X Y : Sq ι) (t : ℝ) :=
  br X (act (Time.heat H t) (Time.heat H t) Y)

include h in
theorem sample_price (X Y : Sq ι) (t : ℝ) :
    sample H X Y t = ∑ i, ∑ j, fourier h X i j * fourier h Y i j *
      Real.exp (-t * omega h i j) := by
  rw [sample,parseval h,act,Time.heat_tr,h.eq,fourier_mul,fourier_mul,Time.fourier_heat]
  simp only [mul_diagonal,diagonal_mul,omega,mul_add,Real.exp_add]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

include h in
theorem sampled (m : ℕ) (δ : ℝ) (X Y : Sq ι) :
    triangle m δ (sample H X Y) = ∑ i, ∑ j, fourier h X i j * fourier h Y i j *
      triangle m δ (fun t => Real.exp (-t*omega h i j)) := by
  rw [show sample H X Y = _ from funext (sample_price h X Y)]
  simp only [triangle_sum,triangle_scale]

theorem weighted_error (x y : ℝ) {a b : ℝ} (h : |a-b| ≤ 1/10^11) :
    |x*y*a - (x*y)*b| ≤ 1/10^11*(x*x + y*y) := by
  rw [← mul_sub,abs_mul]
  have he : |x*y| ≤ x*x + y*y := by
    rw [abs_le]; constructor <;> linarith only [sq_nonneg x,sq_nonneg y,
      sq_nonneg (x-y),sq_nonneg (x+y)]
  rw [mul_comm _ (x*x+y*y)]
  exact mul_le_mul he h (abs_nonneg _) ((abs_nonneg _).trans he)

include h in
theorem sample_error (hm : 0 < m) (hp : 0 < δ)
    (hs : δ ≤ 1/10^16) (hg : 10^16 ≤ m*δ) {X : Sq ι} (Y : Sq ι) (hx : Above h X 0.0232) :
    |triangle m δ (sample H X Y) - resol h X Y| ≤ 1/10^11 * (br X X + br Y Y) := by
  rw [sampled h,resol_eq,parseval h X X,parseval h Y Y]
  simp only [← sum_sub_distrib,← sum_add_distrib,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ =>
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_))
  by_cases g : omega h i j < 0.0232
  · simp only [hx i j g,zero_mul,zero_div,sub_zero,abs_zero,zero_add]
    exact mul_nonneg (by norm_num) (mul_self_nonneg _)
  rw [show fourier h X i j * fourier h Y i j / omega h i j =
      fourier h X i j * fourier h Y i j * (1 / omega h i j) by ring]
  exact weighted_error _ _ (triangle_bounds hm hp (by linarith only [g]) hs hg)

end Optic
end Mol
end Plaquette
