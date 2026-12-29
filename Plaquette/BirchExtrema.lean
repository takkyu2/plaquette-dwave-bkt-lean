module

public import Plaquette.BirchLevels
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Finite-volume free energy converges to the bottom of the physical spectrum. -/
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

variable [Nonempty ι] {M : CM ι}

def Lowest (M : CM ι) (a : ℝ) := IsLeast (spectrum ℝ M) a

theorem bottom (h : M.IsHermitian) : ∃ a, Lowest M a := by
  obtain ⟨i,_,hi⟩ := exists_min_image univ h.eigenvalues univ_nonempty
  refine ⟨h.eigenvalues i,h.eigenvalues_mem_spectrum_real i,?_⟩
  intro z hz
  rw [h.spectrum_real_eq_range_eigenvalues] at hz
  obtain ⟨j,rfl⟩ := hz
  exact hi j (mem_univ j)

def price (M : CM ι) (β : ℝ) := -β⁻¹ * Real.log (exp ((-β) • M)).trace.re

theorem cost (h : M.IsHermitian) {a : ℝ} (ha : Lowest M a) {β : ℝ} (hb : 0 < β) :
    a - Real.log (Fintype.card ι) / β ≤ price M β ∧ price M β ≤ a := by
  let s := ∑ i, Real.exp (-β*h.eigenvalues i)
  have hl : Real.exp (-β*a) ≤ s := by
    have hh := ha.1
    rw [h.spectrum_real_eq_range_eigenvalues] at hh
    obtain ⟨i,rfl⟩ := hh
    exact single_le_sum (f:=fun j => Real.exp (-β*h.eigenvalues j))
      (fun j _ => (Real.exp_pos _).le) (mem_univ i)
  have hu : s ≤ (Fintype.card ι:ℝ) * Real.exp (-β*a) := by
    apply le_trans (b:=∑ _i : ι, Real.exp (-β*a))
    · exact sum_le_sum fun i _ => Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
        (ha.2 (h.eigenvalues_mem_spectrum_real i)) (by linarith))
    simp
  have hp := (Real.exp_pos _).trans_le hl
  have h₁ := Real.log_le_log hp hu
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',Real.log_exp] at h₁
  have h₂ := Real.log_le_log (Real.exp_pos _) hl
  rw [Real.log_exp] at h₂
  rw [price,moments h,Complex.ofReal_re]
  change a - Real.log _ / β ≤ -β⁻¹ * Real.log s ∧ -β⁻¹ * Real.log s ≤ a
  constructor <;> field_simp <;> linarith only [h₁,h₂]

theorem limit (h : M.IsHermitian) {a : ℝ} (ha : Lowest M a) :
    Tendsto (price M) atTop (𝓝 a) := by
  have hh : Tendsto (fun β : ℝ => a - Real.log (Fintype.card ι) / β) atTop (𝓝 a) := by
    simpa using (tendsto_const_nhds (x:=a)).sub
      ((tendsto_const_nhds (x:=Real.log (Fintype.card ι))).div_atTop
        (show Tendsto (fun q : ℝ => q) atTop atTop from tendsto_id))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hh tendsto_const_nhds
    ((eventually_gt_atTop (0:ℝ)).mono fun _ hb => (cost h ha hb).1)
    ((eventually_gt_atTop (0:ℝ)).mono fun _ hb => (cost h ha hb).2)

end Birch
end Plaquette
