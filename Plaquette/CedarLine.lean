module

public import Plaquette.GroundMean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A simple lowest eigenvalue identifies the full zero-temperature functional. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
open Matrix Tensor
open scoped Kronecker
namespace Cedar

variable {κ ι : Type} [Fintype κ] [DecidableEq κ] [Fintype ι]
  {A C D : Sq κ} {T : ι → Sq κ} {r : ι → ℝ} {e : ℝ}

open Plaquette.Lattice Plaquette.Lattice.Time Filter Topology
variable [Nonempty κ] {H : Sq κ} {x : κ → ℝ}

def Line (H : Sq κ) (x : κ → ℝ) (e : ℝ) : Prop :=
  x ⬝ᵥ x = 1 ∧ H *ᵥ x = e • x ∧
  (∀ y, e * (y ⬝ᵥ y) ≤ y ⬝ᵥ H *ᵥ y) ∧
  (∀ y, H *ᵥ y = e • y → ∃ z : ℝ, y = z • x) ∧
  ∀ B, Tendsto (fun β => state H β B) atTop (𝓝 (x ⬝ᵥ B *ᵥ x))

theorem bottom_bound (h : H.IsSymm) (y : κ → ℝ) :
    lowest h * (y ⬝ᵥ y) ≤ y ⬝ᵥ H *ᵥ y := by
  let w := (Q h)ᵀ *ᵥ y
  have hw : Q h *ᵥ w = y := by rw [show w = (Q h)ᵀ *ᵥ y from rfl,mulVec_mulVec,unitR,one_mulVec]
  have hq (B : Sq κ) : y ⬝ᵥ B *ᵥ y = w ⬝ᵥ (fourier h B) *ᵥ w := by
    rw [fourier,act,transpose_transpose,← mulVec_mulVec,← mulVec_mulVec,hw,
      dotProduct_mulVec w,vecMul_transpose,hw]
  have hh : y ⬝ᵥ y = w ⬝ᵥ w := by
    simpa only [fourier,act,transpose_transpose,mul_one,unitL,one_mulVec] using hq 1
  rw [hh,hq,fourier_base,dotProduct,dotProduct,Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mulVec_diagonal]
  nlinarith only [mul_le_mul_of_nonneg_right (lowest_le h i) (mul_self_nonneg (w i))]

theorem line_of_unique (h : H.IsSymm) (hx : x ⬝ᵥ x = 1) (he : H *ᵥ x = lowest h • x)
    (hu : ∀ y, H *ᵥ y = lowest h • y → ∃ z : ℝ, y = z • x) :
    Line H x (lowest h) := by
  refine ⟨hx,he,bottom_bound h,hu,fun B => ?_⟩
  have hv (i : κ) : indicator h i * fourier h B i i = indicator h i * (x ⬝ᵥ B *ᵥ x) := by
    rw [indicator]
    split
    · next hl =>
      obtain ⟨z,hz⟩ := hu (mode h i) (by rw [mode_eigen,hl])
      have hn := mode_norm h i
      rw [hz,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,hx,mul_one] at hn
      rw [fourier_apply,br_rank,hz,mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,
        smul_eq_mul,← mul_assoc z,hn,one_mul]
    · simp
  have hm : groundMean h B = x ⬝ᵥ B *ᵥ x := by
    simp only [groundMean,hv,← Finset.sum_mul]
    exact mul_div_cancel_left₀ _ (degeneracy_pos h).ne'
  rw [← hm]
  exact zero_temperature h B

end Cedar
end Plaquette
