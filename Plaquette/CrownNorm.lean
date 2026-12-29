module

public import Plaquette.CrownWidth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Every unital real matrix embedding preserving transpose contracts the Euclidean operator norm. Iterate the Gram product. -/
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

theorem embedded_norm {ι : Type} [Fintype ι] [DecidableEq ι]
    (E : Sq κ →ₐ[ℝ] Sq ι) (h : ∀ A, (E A)ᵀ = E Aᵀ) (X : Sq κ) :
    ‖E X‖ ≤ ‖X‖ := by
  by_contra! hx
  have hp : 0 < ‖X‖ := lt_of_le_of_ne (norm_nonneg _) (fun hu => by
    rw [norm_eq_zero.mp hu.symm,map_zero] at hx;simp at hx)
  let L := E.toLinearMap.toContinuousLinearMap
  let k := ‖E X‖/‖X‖
  have hk : 1 < k := (one_lt_div hp).mpr hx
  have hh (j : ℕ) : ∃ Y, 0 < ‖Y‖ ∧ k^(j+1)*‖Y‖ ≤ ‖E Y‖ := by
    induction j with
    | zero => exact ⟨X,hp,by simp [k,hp.ne']⟩
    | succ j ih =>
      obtain ⟨Y,hy,he⟩ := ih
      refine ⟨Yᵀ*Y,by rw [gram_norm];positivity,?_⟩
      rw [map_mul,← h,gram_norm,gram_norm]
      refine le_trans ?_ (pow_le_pow_left₀ (by positivity) he 2)
      rw [mul_pow,← pow_mul]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hk.le (by omega)) (sq_nonneg _)
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt ‖L‖ hk
  obtain ⟨Y,hy,he⟩ := hh j
  exact (hj.trans_le (pow_le_pow_right₀ hk.le (Nat.le_succ j))).not_ge
    ((mul_le_mul_iff_left₀ hy).mp (he.trans (L.le_opNorm Y)))

theorem norm_down : ‖down‖ ≤ 1 := by
  have he : Projection (downᵀ*down) := by
    refine ⟨by rw [IsSymm,transpose_mul,transpose_transpose],?_⟩
    ext a b
    cases a <;> cases b <;> norm_num [down,Matrix.mul_apply,single_apply,Fintype.sum_bool]
  have hv := short he
  rw [gram_norm] at hv
  nlinarith

theorem norm_up : ‖up‖ ≤ 1 := by rw [up,norm_tr]; exact norm_down

theorem norm_axial : ‖axial‖ ≤ 1 := by
  have he : axialᵀ*axial = (1/4:ℝ) • (1:Sq Bool) := by
    rw [axial_tr]
    ext a b
    cases a <;> cases b <;> norm_num [axial,diagonal_mul,poleBit]
  have hh := gram_norm axial
  rw [he,norm_smul,norm_one,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/4)] at hh
  nlinarith

end Crown
end Plaquette
