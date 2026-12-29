module

public import Plaquette.PrismCheck
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! Quadratic estimates in real coordinates. Keeping the square avoids norms
on function spaces, where the default instance is the supremum norm. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Seven
open Tensor Matrix
namespace Prism

def Size (x : Vec) (r : ℝ) : Prop := x ⬝ᵥ x ≤ r^2

variable {A : Op Orb} {x y : Vec} {a b : ℝ}

theorem Size.mono (h : Size x a) (ha : 0 ≤ a) (u : a ≤ b) : Size x b :=
  le_trans h (pow_le_pow_left₀ ha u _)

theorem Size.abs (h : Size x a) (k : Size y b) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |x ⬝ᵥ y| ≤ a*b := by
  apply le_of_sq_le_sq _ (mul_nonneg ha hb)
  rw [sq_abs,mul_pow]
  exact (cs _ _).trans (mul_le_mul h k (quad_self _) (sq_nonneg _))

theorem Size.add (h : Size x a) (k : Size y b) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Size (x+y) (a+b) := by
  have t := (abs_le.mp (h.abs k ha hb)).2
  unfold Size at *
  rw [add_dotProduct,dotProduct_add,dotProduct_add,dotProduct_comm y x]
  linarith only [h,k,t]

theorem Size.sub (h : Size x a) (k : Size y b) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Size (x-y) (a+b) := by
  have t := (abs_le.mp (h.abs k ha hb)).1
  unfold Size at *
  rw [sub_dotProduct,dotProduct_sub,dotProduct_sub,dotProduct_comm y x]
  linarith only [h,k,t]

theorem Size.scale (h : Size x a) (c : ℝ) : Size (c • x) (c*a) := by
  unfold Size
  rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,mul_pow,← mul_assoc,← sq]
  exact mul_le_mul_of_nonneg_left h (sq_nonneg _)

theorem Size.act (h : Size x a) (k : Bound A b) (hb : 0 ≤ b) :
    Size (A *ᵥ x) (b*a) := by
  unfold Size
  rw [mul_pow]
  exact (act_size k hb _).trans (mul_le_mul_of_nonneg_left h (sq_nonneg _))

theorem by_row (x : Vec) (a : ℝ) (h : ∀ i : Word, |readV x i| ≤ a) :
    Size x (128*a) := by
  rw [Size,← read_dot,dotProduct]
  refine (sum_le_card_nsmul _ _ (a^2) ?_).trans ?_
  · intro i _
    rw [← sq,← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (h i) _
  · rw [nsmul_eq_mul,card_univ,Fintype.card_fin]
    norm_num
    linarith

end Prism

end Seven
end Plaquette
