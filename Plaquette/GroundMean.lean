module

public import Plaquette.TwoPoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The finite-volume zero-temperature state, allowing arbitrary degeneracy. -/
@[expose] public section
noncomputable section
open Matrix Finset NormedSpace
namespace Plaquette
open scoped Matrix.Norms.L2Operator
namespace Lattice
open Tensor Local


variable {κ : Type} [Fintype κ] [DecidableEq κ]

namespace Time


open Filter Topology

variable [Nonempty κ] {H : Sq κ} (h : H.IsSymm)

theorem exists_bottom : ∃ i, ∀ j, level h i ≤ level h j := by
  obtain ⟨i,_,hi⟩ := exists_min_image univ (level h) univ_nonempty
  exact ⟨i,fun j => hi j (mem_univ _)⟩

def lowest := level h (Classical.choose (exists_bottom h))
def indicator (i : κ) : ℝ := if level h i = lowest h then 1 else 0
def groundMean (A : Sq κ) :=
  (∑ i, indicator h i * fourier h A i i) / (∑ i, indicator h i)

theorem lowest_le (i : κ) : lowest h ≤ level h i :=
  Classical.choose_spec (exists_bottom h) i

theorem degeneracy_pos : 0 < ∑ i, indicator h i := by
  let i := Classical.choose (exists_bottom h)
  have ht : indicator h i = 1 := ite_eq_left rfl
  exact lt_of_lt_of_le (by rw [ht]; norm_num : 0 < indicator h i)
    (single_le_sum (f := indicator h)
      (fun j _ => by unfold indicator; split <;> norm_num) (mem_univ _))

def shiftedWeight (β : ℝ) (i : κ) := Real.exp (β*(lowest h - level h i))

theorem shifted_limit (i : κ) :
    Tendsto (fun β => shiftedWeight h β i) atTop (𝓝 (indicator h i)) := by
  rcases (lowest_le h i).eq_or_lt with hh|hh
  · simp [shiftedWeight,indicator,hh]
  · rw [indicator,ite_eq_right hh.ne']
    exact Real.tendsto_exp_atBot.comp (tendsto_id.atTop_mul_const_of_neg (sub_neg.mpr hh))

theorem state_shifted (β : ℝ) (A : Sq κ) : state H β A =
    (∑ i, shiftedWeight h β i * fourier h A i i) / (∑ i, shiftedWeight h β i) := by
  have he (i : κ) :
      shiftedWeight h β i = Real.exp (β*lowest h) * Real.exp (-β*level h i) := by
    rw [shiftedWeight,← Real.exp_add]
    congr 1; ring
  rw [state_modes h,partition,← trace_fourier h (heat H β),fourier_heat,trace_diagonal]
  simp only [he,mul_assoc,← Finset.mul_sum]
  exact (mul_div_mul_left _ _ (Real.exp_pos _).ne').symm

theorem zero_temperature (A : Sq κ) :
    Tendsto (fun β => state H β A) atTop (𝓝 (groundMean h A)) := by
  simp only [state_shifted h,groundMean]
  exact (tendsto_finsetSum _ (fun i _ => (shifted_limit h i).mul_const _)).div
    (tendsto_finsetSum _ (fun i _ => shifted_limit h i)) (degeneracy_pos h).ne'

theorem ground_state_value : groundMean h H = lowest h := by
  have he (i : κ) : indicator h i * fourier h H i i = indicator h i * lowest h := by
    rw [fourier_base,diagonal_apply_eq,indicator]
    split
    · next hx => rw [hx]
    · simp
  simp only [groundMean,he,← Finset.sum_mul]
  exact mul_div_cancel_left₀ _ (degeneracy_pos h).ne'

end Time

end Lattice
end Plaquette
