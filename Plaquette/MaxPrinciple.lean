module

public import Plaquette.SqGreen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A point maximum principle on the discrete torus via truncation and rigidity of the zero-energy sector. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Height
open Tensor

variable {n : ℕ}

theorem bilinear (f g : Face n) : f ⬝ᵥ (lap n *ᵥ g) =
    ∑ i, (along n i *ᵥ f) ⬝ᵥ (along n i *ᵥ g) := by
  rw [lap,sum_mulVec,dotProduct_sum]
  exact sum_congr rfl fun i _ => by rw [← mulVec_mulVec,dotProduct_mulVec,vecMul_transpose]

def excess (f : Face n) (c : ℝ) (x : Site n) := max (f x - c) 0

theorem stiff_excess (a b c : ℝ) : (max (a-c) 0 - max (b-c) 0)^2 ≤
    (max (a-c) 0 - max (b-c) 0)*(a-b) := by
  rcases le_total (a-c) 0 with ha|ha <;> rcases le_total (b-c) 0 with hb|hb <;>
    simp [ha,hb] <;> nlinarith

theorem excess_bound (f : Face n) (c : ℝ) :
    (excess f c) ⬝ᵥ (lap n *ᵥ excess f c) ≤ (excess f c) ⬝ᵥ (lap n *ᵥ f) := by
  rw [dirichlet,bilinear]
  refine sum_le_sum fun i _ => ?_
  rw [size_eq,dotProduct]
  exact sum_le_sum fun x _ => by simp only [along_at,excess]; exact stiff_excess ..

theorem zero_lap {f : Face n} (h : f ⬝ᵥ (lap n *ᵥ f) ≤ 0) : lap n *ᵥ f = 0 := by
  rw [lap,sum_mulVec]
  refine sum_eq_zero fun i _ => ?_
  have he := dotProduct_self_eq_zero.mp (le_antisymm ((diff_le i f).trans h) (size_pos _))
  rw [← mulVec_mulVec,he,mulVec_zero]

theorem weak_max {f : Face n} {c : ℝ} (u : Site n) (hu : f u ≤ c)
    (h : ∀ x, c < f x → (lap n *ᵥ f) x ≤ 0) (x : Site n) : f x ≤ c := by
  have he : (excess f c) ⬝ᵥ (lap n *ᵥ f) ≤ 0 := by
    refine sum_nonpos fun i _ => ?_
    rcases le_or_gt (f i) c with hh|hh
    · rw [excess,max_eq_right (sub_nonpos.mpr hh),zero_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (le_max_right ..) (h i hh)
  have hz := harmonic (zero_lap ((excess_bound f c).trans he))
  have hu' := congrFun hz u
  rw [excess,max_eq_right (sub_nonpos.mpr hu),Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one] at hu'
  rw [← hu',zero_smul] at hz
  have h₀ : excess f c x = 0 := congrFun hz x
  exact sub_nonpos.mp ((le_max_left ..).trans_eq h₀)

end Height
end Plaquette
