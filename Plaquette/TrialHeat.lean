module

public import Plaquette.HeatGap
public import Plaquette.Laws
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A tangent bound and an off-diagonal variational estimate for a positive contraction. -/
@[expose] public section
noncomputable section
open Matrix Finset NormedSpace
namespace Plaquette
open scoped Matrix.Norms.L2Operator
namespace Lattice
open Tensor Local


variable {κ : Type} [Fintype κ] [DecidableEq κ]

namespace Time


variable {H : Sq κ} (h : H.IsSymm)

def liftHeat (K : Sq κ) (d t : ℝ) := Real.exp (t*d) • heat K t

include h in
theorem lift_sym (d t : ℝ) : (liftHeat H d t).IsSymm := by
  rw [IsSymm,liftHeat,transpose_smul,heat_tr,h.eq]

include h in
theorem lift_pos (d t : ℝ) (x : κ → ℝ) : 0 ≤ x ⬝ᵥ (liftHeat H d t *ᵥ x) := by
  have e : heat H t = (heat H (t/2))ᵀ * heat H (t/2) := by
    rw [heat_tr,h.eq,← heat_add,add_halves]
  rw [liftHeat,e,smul_mulVec,dotProduct_smul,smul_eq_mul,gram_quad]
  exact mul_nonneg (Real.exp_pos _).le (quad_self _)

include h in
theorem lift_short [Nonempty κ] {d t : ℝ} (ht : 0 ≤ t)
    (hl : ∀ x, d * (x ⬝ᵥ x) ≤ x ⬝ᵥ (H *ᵥ x)) :
    ‖liftHeat H d t‖ ≤ 1 := by
  rw [liftHeat,norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  refine (mul_le_mul_of_nonneg_left (semigroup_decay h hl ht) (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add,neg_mul,add_neg_cancel,Real.exp_zero]

include h in
theorem lift_tangent (d t : ℝ) (x : κ → ℝ) :
    x ⬝ᵥ x - t*(x ⬝ᵥ (H *ᵥ x) - d*(x ⬝ᵥ x)) ≤ x ⬝ᵥ (liftHeat H d t *ᵥ x) := by
  let y := (Q h)ᵀ *ᵥ x
  have he : Q h *ᵥ y = x := by unfold y; rw [mulVec_mulVec,unitR,one_mulVec]
  have ea (A : Sq κ) : y ⬝ᵥ (fourier h A *ᵥ y) = x ⬝ᵥ (A *ᵥ x) := by
    rw [fourier,act,transpose_transpose,← mulVec_mulVec,he,← mulVec_mulVec,dotProduct_mulVec,
      ← mulVec_transpose,transpose_transpose,he]
  have hn : x ⬝ᵥ x = y ⬝ᵥ y := by
    rw [← he,dotProduct_mulVec,← mulVec_transpose,mulVec_mulVec,unitL,one_mulVec]
  rw [liftHeat,smul_mulVec,dotProduct_smul,smul_eq_mul,← ea,← ea,hn,fourier_base,fourier_heat]
  simp only [dotProduct,mulVec_diagonal,Finset.mul_sum,← sum_sub_distrib]
  apply sum_le_sum
  intro i hi
  have hh := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (t*d + -t*level h i))
    (mul_self_nonneg (y i))
  rw [Real.exp_add] at hh
  linarith only [hh]

theorem trial_mixed {F : Sq κ} (hf : F.IsSymm) (hn : ‖F‖ ≤ 1)
    (hp : ∀ u, 0 ≤ u ⬝ᵥ (F *ᵥ u)) (x y v : κ → ℝ)
    (hx : x ⬝ᵥ x ≤ 2) (hy : y ⬝ᵥ y ≤ 1)
    (h₁ : 1.3929 ≤ v ⬝ᵥ x) (h₂ : 0.9894 ≤ v ⬝ᵥ y)
    (hv : v ⬝ᵥ v = 1) (hc : 0.99984 ≤ v ⬝ᵥ (F *ᵥ v)) :
    1.34 ≤ y ⬝ᵥ (F *ᵥ x) := by
  have he (u : κ → ℝ) : u ⬝ᵥ (F *ᵥ u) ≤ u ⬝ᵥ u :=
    (le_abs_self _).trans ((abs_form F u).trans (mul_le_of_le_one_left (quad_self _) hn))
  have hab : x ⬝ᵥ (F *ᵥ y) = y ⬝ᵥ (F *ᵥ x) := by
    rw [dotProduct_mulVec,← mulVec_transpose,hf.eq,dotProduct_comm]
  have h₃ := hp (x + (1.4:ℝ) • y - (2.77:ℝ) • v)
  have h₄ := he (x + (1.4:ℝ) • y - (5.54:ℝ) • v)
  have h₅ := he (x - (1.4:ℝ) • y)
  simp only [mulVec_sub,mulVec_add,mulVec_smul,dotProduct_sub,dotProduct_add,
    dotProduct_smul,sub_dotProduct,add_dotProduct,smul_dotProduct,smul_eq_mul,
    dotProduct_comm x v,dotProduct_comm y v,hab] at h₃ h₄ h₅
  linarith only [h₃,h₄,h₅,hx,hy,h₁,h₂,hv,hc]

end Time

end Lattice
end Plaquette
