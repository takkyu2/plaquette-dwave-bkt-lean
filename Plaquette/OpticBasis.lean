module

public import Plaquette.OpticWeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Orthogonal time-bin functions for the surface creation and annihilation operators. -/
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

variable (l : Levels) (m : ℕ) (δ : ℝ)

def coef := Tensor.level (kernel_sym l m δ)
def vec (l : Levels) {m : ℕ} (δ : ℝ) (a : Fin m) := Tensor.mode (kernel_sym l m δ) a
def total := (∑ i, ∑ j, kernel l m δ i j ^ 2)
def strength := δ * total l m δ / m
def mult (l : Levels) {m : ℕ} (δ : ℝ) (a : Fin m) := coef l m δ a / (8*total l m δ)

theorem vec_dot (i j : Fin m) :
    (∑ a, vec l δ i a * vec l δ j a) = if i = j then 1 else 0 := by
  have he := congrFun (congrFun (unitL (kernel_sym l m δ)) i) j
  simpa only [vec,mode,col_apply,Matrix.mul_apply,transpose_apply,Matrix.one_apply] using he

theorem vec_small (i a : Fin m) : |vec l δ i a| ≤ 1 := by
  have hh : vec l δ i a * vec l δ i a ≤ ∑ j, vec l δ i j * vec l δ i j :=
    single_le_sum (f:=fun j => vec l δ i j * vec l δ i j)
      (fun _ _ => mul_self_nonneg _) (mem_univ a)
  rw [vec_dot,ite_eq_left rfl] at hh
  exact (sq_le_one_iff_abs_le_one _).mp (by rwa [sq])

theorem basis_sum (i j : Fin m) :
    ∑ a : Fin m, coef l m δ a * vec l δ a i * vec l δ a j = kernel l m δ i j := by
  have he := inverse_fourier (kernel_sym l m δ) (kernel l m δ)
  rw [fourier_base] at he
  have hh := congrFun (congrFun he i) j
  simp only [inverse,act,Matrix.mul_apply (N:=(Q (kernel_sym l m δ))ᵀ),
    mul_diagonal,transpose_apply] at hh
  simpa only [vec,coef,mode,col_apply,mul_comm (level _ _)] using hh

theorem coef_norm :
    ∑ a, coef l m δ a ^ 2 = total l m δ := by
  have he := parseval (kernel_sym l m δ) (kernel l m δ) (kernel l m δ)
  rw [br_entries,fourier_base] at he
  simp only [diagonal_apply,ite_mul,mul_ite,mul_zero,zero_mul,ite_true,
    sum_ite_eq,mem_univ] at he
  simp only [total,coef,sq]
  exact he.symm

theorem mult_sum (i j : Fin m) :
    ∑ a : Fin m, mult l δ a * vec l δ a i * vec l δ a j =
      kernel l m δ i j / (8*total l m δ) := by
  simp only [mult,div_mul_eq_mul_div,← sum_div,basis_sum]

theorem mult_norm :
    ∑ a : Fin m, mult l δ a ^ 2 = total l m δ / (8*total l m δ)^2 := by
  simp only [mult,div_pow,← sum_div,coef_norm]

theorem total_nn : 0 ≤ total l m δ := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
theorem mult_l1 (hp : 1 ≤ total l m δ) : ∑ a : Fin m, |mult l δ a| ≤ m := by
  have ht : 0 < total l m δ := by linarith
  have he (a : Fin m) : |mult l δ a| ≤ 1 := by
    rw [mult,abs_div,abs_of_pos (by positivity : 0 < 8 * total l m δ),div_le_iff₀ (by positivity)]
    have h1 := single_le_sum (s:=univ) (f:=fun i => coef l m δ i ^ 2)
      (fun _ _ => sq_nonneg _) (mem_univ a)
    rw [coef_norm] at h1
    rw [abs_le]
    constructor <;> linarith only [h1,hp,sq_nonneg (coef l m δ a-1),sq_nonneg (coef l m δ a+1)]
  exact (sum_le_sum fun a _ => he a).trans_eq (by simp)

end Optic
end Mol
end Plaquette
