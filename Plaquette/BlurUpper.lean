module

public import Plaquette.BlurField
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! A finite exceptional set contributes at most its cardinality times the peak of the lazy kernel. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Crystal
namespace Light
open Filter Topology Real

open scoped ComplexConjugate
set_option synthInstance.maxSize 4096
variable {n d : ℕ}

namespace Blur
variable {k : ℕ} {x : ℝ}

open Far

variable {R : ℕ} {q τ : ℝ} {K : Grid n d → Grid n d → ℝ}

theorem near_cost (x : Grid n d) (R : ℕ) (ht : 0 ≤ τ) :
    ∑ y, (if x-y ∈ (region n R).image (embed d) then τ else 0) ≤
      (region n R).card * τ := by
  let T := (region n R).image (embed d)
  let f (z : Grid n d) := if z ∈ T then τ else 0
  refine (Equiv.sum_comp (Equiv.subLeft x) f).le.trans ?_
  unfold f
  rw [← sum_filter,show univ.filter (fun z => z ∈ T) = T by ext; simp,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card_image_le) ht

variable [NeZero n]

theorem cost_row (hg : Gram K) (hr : Layer.Reflections (Plaquette.Lattice.Time.formOf K))
    (hq : 0 ≤ q) (ht : 0 ≤ τ) (hp : ∀ z : Grid n d, back (low k) z ≤ τ)
    (h : ∀ w ∈ region n (k+1), w ∉ region n R → K 0 (embed d w) ≤ q)
    (x : Grid n d) :
    ∑ y, back (low k) (x-y)*K x y ≤ q + (region n R).card * τ := by
  have hu (y : Grid n d) : back (low k) (x-y)*K x y ≤
      back (low k) (x-y)*q + if x-y ∈ (region n R).image (embed d) then τ else 0 := by
    split
    · exact ((mul_le_of_le_one_right (back_low_nn k _) (abs_le.mp (hg.cap x y)).2).trans
        (hp _)).trans (le_add_of_nonneg_left (mul_nonneg (back_low_nn k _) hq))
    next hy =>
      rw [add_zero]
      by_cases he : inBox (k+1) (x-y)
      · exact mul_le_mul_of_nonneg_left
          (spread hg hr h x y he (fun e => hy (mem_image.mpr (as_embed.mp e)))) (back_low_nn k _)
      rw [finite_time k _ he,zero_mul,zero_mul]
  refine (sum_le_sum fun y _ => hu y).trans ?_
  rw [sum_add_distrib,← sum_mul,row,one_mul]
  exact add_le_add_right (near_cost x R ht) _

theorem cost (hg : Gram K) (hr : Layer.Reflections (Plaquette.Lattice.Time.formOf K))
    (hq : 0 ≤ q) (ht : 0 ≤ τ) (hp : ∀ z : Grid n d, back (low k) z ≤ τ)
    (h : ∀ w ∈ region n (k+1), w ∉ region n R → K 0 (embed d w) ≤ q) :
    mass (low k) (spectral K) ≤ (q + (region n R).card * τ) * vol n d := by
  rw [trace_formula]
  refine (sum_le_sum fun x _ => cost_row hg hr hq ht hp h x).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul,mul_comm]

end Blur

end Light
end Crystal
end Plaquette
