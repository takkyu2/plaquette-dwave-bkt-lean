module

public import Plaquette.BirchReal
public import Plaquette.GroundMean
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A simple top level leaves strictly positive excitation energies in all other modes. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
open Matrix Tensor Filter Topology
open scoped ContDiff
namespace Birch
set_option synthInstance.maxSize 4096

variable {ι : Type} [Fintype ι] {B C D : Sq ι} {x : ι → ℝ} {e : ℝ}

open NormedSpace
open scoped Matrix.Norms.Operator
variable [DecidableEq ι]

def center (B : Sq ι) (e : ℝ) := e • (1:Sq ι) - B

def point (x : ι → ℝ) := (x ⬝ᵥ x)⁻¹ • vecMulVec x x

omit [DecidableEq ι] in
theorem point_times (x y : ι → ℝ) :
    point x *ᵥ y = ((x ⬝ᵥ x)⁻¹ * (x ⬝ᵥ y)) • x := by
  ext i
  simp only [point,mulVec,dotProduct,Matrix.smul_apply,smul_eq_mul,vecMulVec_apply,
    Pi.smul_apply,Finset.sum_mul,Finset.mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem Top.center_symm (h : Top B x e) : (center B e).IsSymm := by
  simp only [IsSymm,center,transpose_sub,transpose_smul,transpose_one,h.symm.eq]

theorem Top.level (h : Top B x e) {y : ι → ℝ} {a : ℝ}
    (hy : y ⬝ᵥ y = 1) (he : center B e *ᵥ y = a • y) :
    (a = 0 ∧ point x *ᵥ y = y) ∨ (0 < a ∧ point x *ᵥ y = 0) := by
  have hu : B *ᵥ y = (e-a) • y := by
    rw [center,sub_mulVec,smul_mulVec,one_mulVec] at he
    rw [sub_smul,← he]
    abel
  rw [point_times]
  rcases lt_or_ge 0 a with ha|ha
  · have hh := dotProduct_mulVec x B y
    rw [hu,← mulVec_transpose,h.symm.eq,h.eig,smul_dotProduct,dotProduct_smul,
      smul_eq_mul,smul_eq_mul] at hh
    have hz : x ⬝ᵥ y = 0 := (mul_eq_zero.mp (show a * (x ⬝ᵥ y) = 0 by
      linarith only [hh])).resolve_left ha.ne'
    exact .inr ⟨ha,by rw [hz,mul_zero,zero_smul]⟩
  have hn : y ≠ 0 := by intro h';simp [h'] at hy
  obtain ⟨he',z,hz⟩ := h.order _ hn _ hu (by linarith)
  left
  refine ⟨by linarith,?_⟩
  rw [hz,dotProduct_smul,smul_eq_mul,mul_comm z,← mul_assoc,inv_mul_cancel₀ h.ne,one_mul]

end Birch
end Plaquette
