module

public import Plaquette.CrownRibbon
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Norm and trace costs for the sum over reserved charges. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Crown
open Filter Topology
variable {t w v u x y r q n γ : ℝ}

open Matrix NormedSpace Tensor
open scoped Matrix.Norms.L2Operator
variable {κ : Type} [Fintype κ] [DecidableEq κ]
  {A C R S Z P Q X Y : Sq κ} {f : Sq κ →ₗ[ℝ] ℝ}

variable {J : Type} [Fintype J] [DecidableEq J] {i j : J}

open Plaquette.Lattice
variable {μ : Sq κ →ₗ[ℝ] ℝ} {a b c d ε : ℝ}

variable {K X Y B U V : Double J} {s z : ℝ} {l p : ℕ}

variable {F G : Finset (Tag J)} {k : ℤ} {i : Tag J}

variable {f : ℕ → Tag J} {m n : ℕ} {j : ℤ}

theorem full_count (p : ℕ) : ((strings p).card:ℝ) ≤ 3^p := by
  rw [count_strings]
  induction p with
  | zero => simp
  | succ p ih =>
    rw [pow_succ]
    push_cast at *
    linarith [Nat.cast_nonneg (α:=ℝ) p]

theorem stack_cost [Nonempty κ] {W : ℕ → Sq κ} (n : ℕ) (h : ∀ i, ‖W i‖ ≤ a) :
    ‖stack W n‖ ≤ a^n := by
  induction n with
  | zero =>
    rw [stack,pow_zero]
    simp
  | succ n ih =>
    rw [stack,pow_succ]
    exact product_le ih (h n)

theorem bouquet_norm [Nonempty κ] (p : ℕ) {W : ℕ → Bool → Sq κ} (hx : 0 < x)
    (hc : 1 ≤ c) (hw : ∀ i d, ‖W i d‖ ≤ x*c) : ‖bouquet p W x‖ ≤ (3*c)^p := by
  have ht (j) (hj : j ∈ strings p) : ‖(x⁻¹^j.natAbs) • ribbon W j‖ ≤ c^p := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
    refine (mul_le_mul_of_nonneg_left (stack_cost j.natAbs (fun i => hw i (upwards j)))
      (by positivity : 0 ≤ x⁻¹^j.natAbs)).trans ?_
    rw [← mul_pow,inv_mul_cancel_left₀ hx.ne']
    exact pow_le_pow_right₀ hc ((mem_strings _).mp hj)
  refine (norm_sum_le ..).trans ((sum_le_sum ht).trans ?_)
  rw [sum_const,nsmul_eq_mul,mul_pow]
  exact mul_le_mul_of_nonneg_right (full_count p) (by positivity)

theorem bouquet_exact (hr : 0 < r) (hk : |k| ≤ p) (a : ℝ) :
    ∑ j ∈ strings p, r⁻¹^j.natAbs * filterCharge (k+j) (a*r^j.natAbs) = a := by
  rw [sum_eq_single_of_mem (-k) (show -k ∈ strings p by rw [strings,mem_Icc];have := abs_le.mp hk;constructor <;> omega)]
  · rw [filterCharge,add_neg_cancel,ite_eq_left rfl,mul_left_comm,← mul_pow,
      inv_mul_cancel₀ hr.ne',one_pow,mul_one]
  intro j _ hj
  rw [filterCharge,ite_eq_right (by omega : k+j ≠ 0),mul_zero]

end Crown
end Plaquette
