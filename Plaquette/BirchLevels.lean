module

public import Plaquette.BirchReal
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Hermitian matrices, their true complex eigenvalues and the electronic heat trace. -/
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

variable {M : CM ι}

theorem diagonalize (h : M.IsHermitian) :
    ∃ Q : (CM ι)ˣ, M = ↑Q * diagonal (fun i => (h.eigenvalues i:ℂ)) * ↑Q⁻¹ := by
  let U := h.eigenvectorUnitary
  refine ⟨⟨U,star (U:CM ι),U.property.2,U.property.1⟩,?_⟩
  exact h.spectral_theorem

theorem attained (h : M.IsHermitian) {y : ι → ℂ} (hy : y ≠ 0) {a : ℂ}
    (ha : M *ᵥ y = a • y) : ∃ i, a = (h.eigenvalues i:ℂ) := by
  obtain ⟨Q,hQ⟩ := diagonalize h
  have hn : (↑Q⁻¹ : CM ι) *ᵥ y ≠ 0 := by
    intro he
    apply hy
    rw [← one_mulVec y,← Q.mul_inv,← mulVec_mulVec,he,mulVec_zero]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  have hh := congrArg (fun x => (↑Q⁻¹ : CM ι) *ᵥ x) ha
  simp only [mulVec_mulVec,mulVec_smul] at hh
  conv_lhs at hh => rw [hQ,← mul_assoc,← mul_assoc,Q.inv_mul,one_mul,← mulVec_mulVec]
  have he := congrFun hh i
  rw [mulVec_diagonal,Pi.smul_apply,smul_eq_mul] at he
  exact ⟨i,mul_right_cancel₀ hi he.symm⟩

theorem moments (h : M.IsHermitian) (β : ℝ) :
    (exp (β • M)).trace = ↑(∑ i, Real.exp (β * h.eigenvalues i)) := by
  obtain ⟨Q,hQ⟩ := diagonalize h
  conv_lhs =>
    rw [hQ,← Matrix.smul_mul,← Matrix.mul_smul,Matrix.exp_units_conj,trace_mul_cycle,Q.inv_mul,
      one_mul,← diagonal_smul,Matrix.exp_diagonal,trace_diagonal]
  rw [Complex.ofReal_sum]
  apply sum_congr rfl
  intro i _
  refine (map_exp (Pi.evalRingHom (fun _ : ι => ℂ) i) (continuous_apply i)
    (β • fun j => (h.eigenvalues j:ℂ))).trans ?_
  change exp (β • (h.eigenvalues i:ℂ)) = _
  simp [Complex.real_smul,← Complex.exp_eq_exp_ℂ]

end Birch
end Plaquette
