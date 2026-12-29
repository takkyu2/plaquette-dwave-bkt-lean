module

public import Plaquette.RealD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Two-site replacement in any cold state. Different squares can
belong to the same cell. No global low-sector projection is used. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
open scoped Matrix.Norms.L2Operator
namespace Lattice
open Tensor Local


variable {κ : Type} [Fintype κ] [DecidableEq κ]

namespace Law

variable {μ : Sq κ →ₗ[ℝ] ℝ} (h : Law μ)
include h

theorem two_ends {A B P Q : Sq κ} (hp : Projection P) (hq : Projection Q)
    (ha : ‖A‖ ≤ 1) (hb : ‖B‖ ≤ 1) (hqA : Commute Q A) (hpB : Commute P B)
    (he : Commute Q P) {u : ℝ}
    (hl : Real.sqrt (μ (1-P)) ≤ u) (hr : Real.sqrt (μ (1-Q)) ≤ u) :
    |μ (A * B) - μ (P*A*P * (Q*B*Q))| ≤ 4*u := by
  have ht : ‖P*A*P‖ ≤ 1 :=
    (product_le (product_le (short hp) ha) (short hp)).trans (by norm_num)
  have hf : Commute Q (P*A*P) := (he.mul_right hqA).mul_right he
  have hi (X Y : Sq κ) (hX : ‖X‖ ≤ 1) (hY : ‖Y‖ ≤ 1)
      {K : Sq κ} (hk : Projection K) (hu : Real.sqrt (μ (1-K)) ≤ u) :
      |μ (X*Y) - μ (K*(X*Y)*K)| ≤ 2*u := by
    exact (h.tail_replace hk _).trans ((mul_le_mul_of_nonneg_left
      ((product_le hX hY).trans_eq (one_mul _)) (by positivity)).trans
      (by rw [mul_one]; exact mul_le_mul_of_nonneg_left hu (by norm_num)))
  have he₁ := hi _ _ ha hb hp hl
  have he₂ := hi _ _ ht hb hq hr
  rw [← Matrix.mul_assoc,Matrix.mul_assoc (P*A),hpB.symm.eq,← Matrix.mul_assoc] at he₁
  rw [← Matrix.mul_assoc,hf.eq,Matrix.mul_assoc (P*A*P),Matrix.mul_assoc (P*A*P)] at he₂
  linarith only [abs_sub_le (μ (A*B)) (μ (P*A*P*B)) (μ (P*A*P*(Q*B*Q))),he₁,he₂]

theorem sym_skew {X Y : Sq κ} (hx : Xᵀ = X) (hy : Yᵀ = -Y) (hc : Commute X Y) :
    μ (X*Y) = 0 := by
  have he := h.tr (X*Y)
  rw [transpose_mul,hx,hy,neg_mul,hc.symm.eq,map_neg] at he
  linarith only [he]

theorem mixed_D {X Y U V : Sq κ} (hx : Xᵀ = X) (hy : Yᵀ = -Y)
    (hu : Uᵀ = U) (hv : Vᵀ = -V) (ha : Commute X V) (hb : Commute U Y)
    (he : μ (X*U) = -μ (Y*V)) (t : ℝ) :
    μ ((t • (X+Y)) * (t • (U+V))ᵀ) = 2*t^2*μ (X*U) := by
  rw [transpose_smul,transpose_add,hu,hv,Matrix.smul_mul,Matrix.mul_smul,
    add_mul,mul_add,mul_add,mul_neg,mul_neg,hb.symm.eq]
  simp only [map_smul,map_add,map_neg,smul_eq_mul,h.sym_skew hx hv ha,h.sym_skew hu hy hb,he]
  ring

end Law

end Lattice
end Plaquette
