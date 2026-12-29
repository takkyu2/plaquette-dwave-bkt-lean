module

public import Plaquette.OpticBasis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Uniform choice of the number and width of bins, prior to the temperature, volume and weak coupling. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open Matrix Tensor Plaquette.Lattice
open scoped Plaquette.Seven Matrix.Norms.L2Operator
namespace Optic
open Real
set_option synthInstance.maxSize 4096

structure Mesh (m : ℕ) (δ : ℝ) : Prop where
  pos : 0 < m
  small : (m:ℝ) ≤ 10^150
  fine : 0 < δ
  step : δ ≤ 1/10^120
  span : (m:ℝ)*δ = 10^20

def length (m : ℕ) (δ : ℝ) := (m:ℝ)*δ
def unit (m : ℕ) (δ : ℝ) := length m δ / 80

theorem choose_mesh : ∃ m δ, Mesh m δ := by
  refine ⟨10^140,1/10^120,?_⟩
  constructor <;> norm_num

namespace Mesh
variable {m : ℕ} {δ : ℝ} (h : Mesh m δ)
include h

theorem many : 1 ≤ (m:ℝ) := by exact_mod_cast (show 1 ≤ m from h.pos)
theorem mpos : 0 < (m:ℝ) := by exact_mod_cast h.pos
theorem span_eq : length m δ = 10^20 := h.span
theorem upos : 0 < unit m δ := by rw [unit,h.span_eq];norm_num
theorem close (l : Levels) : |strength l m δ - (rates l).J| ≤ 2/10^9 := by
  rw [strength,total,kernel_sq]
  exact shape_estimate l h.pos h.fine (h.step.trans (by norm_num)) (by rw [h.span];norm_num)

theorem interval (l : Levels) : 66 ≤ strength l m δ ∧ strength l m δ ≤ 70 := by
  obtain ⟨ha,hb⟩ := abs_le.mp (h.close l)
  constructor <;> linarith only [ha,hb,(rates l).scale.1,(rates l).scale.2]

theorem big (l : Levels) : 1 ≤ total l m δ := by
  have hh := (h.interval l).1
  rw [strength,le_div_iff₀ h.mpos] at hh
  apply le_of_mul_le_mul_left _ h.fine
  linarith only [hh,h.many,h.step]

theorem positive (l : Levels) : 0 < total l m δ :=
  lt_of_lt_of_le zero_lt_one (h.big l)

theorem square_ratio (l : Levels) : (m:ℝ)^2 ≤ 10^20 * total l m δ := by
  have hh := (h.interval l).1
  rw [strength,le_div_iff₀ h.mpos] at hh
  have he := mul_le_mul_of_nonneg_left hh h.mpos.le
  rw [← mul_assoc (m:ℝ) δ,h.span] at he
  linarith only [he,sq_nonneg (m:ℝ)]

theorem kernel_l1 (l : Levels) :
    (∑ i, ∑ j, |kernel l m δ i j|) ≤ 10^20 * total l m δ := by
  have he (x : ℝ) : |x| ≤ (1 + x^2)/2 := by
    rw [abs_le]
    constructor <;> linarith only [sq_nonneg (x+1),sq_nonneg (x-1)]
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ => he (kernel l m δ i j)).trans ?_
  simp only [← sum_div,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,card_univ,Fintype.card_fin]
  change ((m:ℝ)*m + total l m δ)/2 ≤ _
  linarith only [h.square_ratio l,h.positive l]
end Mesh

end Optic
end Mol
end Plaquette
