module

public import Plaquette.PlaneLimits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Macroscopic eigenvalues in the full ground-projection density matrices, including diagonal contributions. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
open scoped Matrix.Norms.L2Operator
namespace Crystal
open Tensor Local Plaquette.Lattice Mirror
set_option synthInstance.maxSize 4096


variable {n d M : ℕ}


open Sheet
variable {g β c : ℝ} {μ : Sq (bulk n d) →ₗ[ℝ] ℝ}

theorem uniform_weight (hm : Law μ)
    (h : ∀ x y : Grid n d, x ≠ y → c ≤ μ (totalPair 64 x * (totalPair 64 y)ᵀ)) :
    volume n d * ((volume n d - 1)*c) ≤ μ
      ((∑ x, totalPair 64 x) * (∑ x, totalPair 64 x)ᵀ) := by
  have hh (x y : Grid n d) :
      c - (if x = y then c else 0) ≤ μ (totalPair 64 x * (totalPair 64 y)ᵀ) := by
    by_cases he : x = y
    · subst y
      rw [ite_eq_left rfl,sub_self]
      have hp := hm.square (totalPair 64 x)ᵀ
      rw [transpose_transpose] at hp
      exact hp
    · rw [ite_eq_right he,sub_zero]
      exact h _ _ he
  have ht := sum_le_sum (s := univ) fun x _ => sum_le_sum (s := univ) fun y _ => hh x y
  simp only [sum_sub_distrib,sum_ite_eq,ite_true,mem_univ,sum_const,nsmul_eq_mul,card_univ] at ht
  rw [transpose_sum,Matrix.sum_mul]
  simp only [Matrix.mul_sum,map_sum]
  unfold volume
  exact le_trans (by exact le_of_eq (by ring)) ht

theorem extensive (hm : Law μ)
    (h : ∀ x y : Grid n d, x ≠ y → c ≤ μ (totalPair 64 x * (totalPair 64 y)ᵀ)) :
    ∃ (ev : ℝ) (v : PairBasis n d → ℝ),
      512 * (volume n d - 1) * c ≤ ev ∧
      v ⬝ᵥ v = 1 ∧ pairDensity μ makePair *ᵥ v = ev • v := by
  refine large_mode (density_sym hm makePair) (waveD n d)
    (by rw [wave_weight]; exact div_pos (volume_pos _ _) (by norm_num)) ?_
  rw [combine_form,wave_apply,wave_weight]
  exact le_trans (by exact le_of_eq (by ring)) (uniform_weight hm h)

theorem planar_yang (hd : 0 < d) (he : Even d) (hg : 0 < g) (hi : g ≤ 10^(-18:ℤ))
    (hc : effort (d+1) ≤ β*g^2) :
    ∃ (ev : ℝ) (v : PairBasis 2 d → ℝ),
      512 * (volume 2 d - 1) * 0.01105 ≤ ev ∧
      v ⬝ᵥ v = 1 ∧ density 2 d g β *ᵥ v = ev • v :=
  extensive (distribution_law hd (by decide) g β)
    (fun _ _ h => planar_order hd he hg hi h (.inl le_rfl) hc)

theorem planar_ground_yang (hd : 0 < d) (he : Even d) (hg : 0 < g) (hi : g ≤ 10^(-18:ℤ)) :
    let μ := Time.bottom (generator_sym (by omega : 0 < d) (by decide : 64+2*2 ≤ 70) g)
    ∃ (ev : ℝ) (v : PairBasis 2 d → ℝ),
      512 * (volume 2 d - 1) * 0.01105 ≤ ev ∧
      v ⬝ᵥ v = 1 ∧ pairDensity μ makePair *ᵥ v = ev • v :=
  extensive (Time.bottom_law _) (fun _ _ h => (planar_zero hd he hg hi h).2.1)

theorem cubic_ground_yang (hd : 128 ≤ d) (he : Even d) (hg : 0 < g) (hi : g ≤ 10^(-18:ℤ)) :
    let μ := Time.bottom (generator_sym (by omega : 0 < d) (by decide : 64+2*3 ≤ 70) g)
    ∃ (ev : ℝ) (v : PairBasis 3 d → ℝ),
      512 * (volume 3 d - 1) * 0.00507 ≤ ev ∧
      v ⬝ᵥ v = 1 ∧ pairDensity μ makePair *ᵥ v = ev • v :=
  extensive (Time.bottom_law _) (fun _ _ h => (zero_corr hd he hg hi h).2.1)

end Crystal
end Plaquette
