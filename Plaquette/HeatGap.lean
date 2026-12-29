module

public import Plaquette.TracePower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The one-square heat kernel in the full algebra. An auxiliary
positive shift on the low sector is used only for this norm estimate. -/
@[expose] public section
noncomputable section
open Matrix Finset NormedSpace
namespace Plaquette
open scoped Matrix.Norms.L2Operator
namespace Lattice
open Tensor Local


variable {κ : Type} [Fintype κ] [DecidableEq κ]

namespace Time


variable {H X : Sq κ}

open scoped Matrix.Norms.Operator in
theorem heat_through {K : Sq κ} (h : SemiconjBy X K H) (t : ℝ) :
    X * heat K t = heat H t * X := by
  have he : SemiconjBy X ((-t) • K) ((-t) • H) := by
    rw [SemiconjBy,Matrix.mul_smul,Matrix.smul_mul,h.eq]
  exact he.exp_right

theorem heat_kills (h : H*X = 0) (t : ℝ) : heat H t * X = X := by
  have he := heat_through (show SemiconjBy X 0 H by rw [SemiconjBy,h,mul_zero]) t
  rw [heat,smul_zero,exp_zero,mul_one] at he
  exact he.symm

theorem heat_shift (h : Commute H X) (t : ℝ) :
    heat (H+X) t = heat H t * heat X t := by
  rw [heat,heat,heat,smul_add]
  exact Matrix.exp_add_of_commute _ _ ((h.smul_left _).smul_right _)

variable [Nonempty κ]

theorem change_basis (h : H.IsSymm) (X : Sq κ) :
    ‖X‖ ≤ ‖fourier h X‖ := by
  have hh : ‖Q h‖ ≤ 1 := by
    have he := gram_norm (Q h)
    rw [unitL,norm_one] at he
    nlinarith only [he]
  have ht : ‖(Q h)ᵀ‖ ≤ 1 := (norm_tr _).le.trans hh
  have he := product_le (product_le hh (le_refl ‖fourier h X‖)) ht
  rw [one_mul,mul_one] at he
  exact (congrArg norm (inverse_fourier h X).symm).trans_le he

theorem semigroup_decay (h : H.IsSymm) {d : ℝ}
    (hl : ∀ x, d * (x ⬝ᵥ x) ≤ x ⬝ᵥ (H *ᵥ x)) {t : ℝ} (ht : 0 ≤ t) :
    ‖heat H t‖ ≤ Real.exp (-t*d) := by
  refine (change_basis h _).trans ?_
  rw [fourier_heat,l2_opNorm_diagonal,pi_norm_le_iff_of_nonneg (Real.exp_pos _).le]
  intro i
  rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.exp_le_exp]
  have hh := hl (mode h i)
  rw [mode_eigen,dotProduct_smul,mode_norm,smul_eq_mul,mul_one,mul_one] at hh
  exact mul_le_mul_of_nonpos_left hh (neg_nonpos.mpr ht)

omit [Nonempty κ] in
theorem Rep_zero_shift (E : Rep κ) (t : ℝ) :
    heat E.H t - E.P = E.Q * heat (E.H + edgeGap • E.P) t := by
  have hp : SemiconjBy E.Q (E.H+edgeGap • E.P) E.H := by
    rw [SemiconjBy,mul_add,Matrix.mul_smul,E.high_H,Rep.Q,sub_mul,mul_sub,mul_one,one_mul,
      E.P_proj.idem,E.HP,sub_zero,sub_self,smul_zero,add_zero]
  rw [heat_through hp,Rep.Q,mul_sub,mul_one,heat_kills E.HP]

theorem single_decay (E : Rep κ) {t : ℝ} (ht : 0 ≤ t) :
    ‖heat E.H t - E.P‖ ≤ Real.exp (-t*edgeGap) := by
  have hl (x : κ → ℝ) : edgeGap * (x ⬝ᵥ x) ≤ x ⬝ᵥ ((E.H + edgeGap • E.P) *ᵥ x) := by
    have hh := E.gap x
    rw [Rep.Q,sub_mulVec,one_mulVec,dotProduct_sub] at hh
    rw [add_mulVec,smul_mulVec,dotProduct_add,dotProduct_smul,smul_eq_mul]
    linarith only [hh]
  rw [Rep_zero_shift]
  exact (product_le (short E.Q_proj) (semigroup_decay
    (E.H_sym.add (E.P_proj.symm.smul _)) hl ht)).trans_eq (one_mul _)

theorem single_norm (E : Rep κ) {t : ℝ} (ht : 0 ≤ t) : ‖heat E.H t‖ ≤ 1 := by
  simpa using semigroup_decay E.H_sym (d := 0) (fun x => by simpa using E.nonneg x) ht

end Time

end Lattice
end Plaquette
