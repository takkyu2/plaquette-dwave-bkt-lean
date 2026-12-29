module

public import Plaquette.BirchExtrema
public import Plaquette.BirchDisk
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Factoring a known eigenvalue out of the finite-volume Gibbs trace. -/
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

variable {M : CM ι} {a : ℝ}

theorem scalar (z : ℂ) : exp (z • (1 : CM ι)) = Complex.exp z • (1 : CM ι) := by
  rw [Complex.exp_eq_exp_ℂ]
  have h : Continuous (algebraMap ℂ (CM ι)) :=
    (Algebra.linearMap ℂ (CM ι)).continuous_of_finiteDimensional
  have hp := (map_exp (algebraMap ℂ (CM ι)) h z).symm
  simp only [Algebra.algebraMap_eq_smul_one] at hp
  exact hp

theorem separate (M : CM ι) (β a : ℝ) :
    (exp (β • M)).trace = ↑(Real.exp (β*a)) * (exp (β • (M - (a:ℂ) • 1))).trace := by
  have h : β • M = ((β*a:ℝ):ℂ) • (1:CM ι) + β • (M - (a:ℂ) • 1) := by
    rw [smul_sub,Complex.ofReal_mul,← smul_smul,Complex.coe_smul,add_sub_cancel]
  conv_lhs =>
    rw [h,Matrix.exp_add_of_commute _ _ ((Commute.one_left _).smul_left _),scalar,
      ← Complex.ofReal_exp,smul_mul_assoc,one_mul,trace_smul,smul_eq_mul]

theorem at_least (h : M.IsHermitian) {y : ι → ℂ} (hn : y ≠ 0)
    (hy : M *ᵥ y = 0) (β : ℝ) : 1 ≤ (exp (β • M)).trace.re := by
  obtain ⟨i,hi⟩ := attained h hn (a:=0) (by rw [hy,zero_smul])
  have hz : h.eigenvalues i = 0 := by exact_mod_cast hi.symm
  rw [moments h,Complex.ofReal_re]
  have hh := single_le_sum (f:=fun j => Real.exp (β * h.eigenvalues j))
    (fun _ _ => (Real.exp_pos _).le) (mem_univ i)
  simpa [hz] using hh

theorem lower (h : M.IsHermitian) {y : ι → ℂ} {z : ℂ} (hn : y ≠ 0)
    (hy : M *ᵥ y = z • y) :
    z = (z.re:ℂ) ∧ ∀ β : ℝ, 1 ≤ (exp (β • (M-z • 1))).trace.re := by
  obtain ⟨i,rfl⟩ := attained h hn hy
  refine ⟨by simp,fun β => at_least ?_ hn ?_ β⟩
  · exact h.sub (by simp [IsHermitian])
  rw [sub_mulVec,smul_mulVec,one_mulVec,hy,sub_self]

end Birch
end Plaquette
