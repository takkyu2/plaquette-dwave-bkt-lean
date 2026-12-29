module

public import Plaquette.GrowWhole
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Integration with or without a quadratic response weight. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Horizon
open Filter Topology Harmonic Test Height Coarse.Background
open Coarse hiding square
variable {n d m k : ℕ} {u w : Winding} {U V ε a z : ℝ}

open PairLimit Coarse.Choices
variable {K M p α b t L : ℝ} {x y : Site n} {i : Bool}

variable {f g : Winding → ℝ} {A F G : ℝ}

def mass (K : ℝ) (x y : Site n) := ∑' w, profile K x y w
def total (p M α : ℝ) (n : ℕ) := ∑' w, toll p (allowance p M α) n w
def fee2 (p M α : ℝ) (n : ℕ) (i : Bool) :=
  ∑' w, square i w * toll p (allowance p M α) n w

theorem integrate {B : ℝ} (h : ∀ w : Winding, |f w| ≤ g w)
    (hf : HasSum f F) (hg : HasSum g B) : |F| ≤ B :=
  abs_le.mpr ⟨neg_le.mp (hasSum_le (fun w => (neg_le_abs _).trans (h w)) hf.neg hg),
    hasSum_le (fun w => (le_abs_self _).trans (h w)) hf hg⟩

theorem Close.mass_error (h : Close p M α ε K x y f) (hK : 0 < K) (hf : HasSum f F) :
    |gain K x y * F - α * mass K x y| ≤ α * deviation ε (leak p n) * mass K x y +
      total p M α n := by
  have hs := (profile_sum hK x y).hasSum
  exact integrate h ((hf.mul_left _).sub (hs.mul_left _))
    ((hs.mul_left _).add (toll_sum _ _ _).hasSum)

theorem toll_weight (p A : ℝ) (n : ℕ) (i : Bool) :
    Summable (fun w => square i w * toll p A n w) := by
  refine Summable.of_nonneg_of_le (fun w => mul_nonneg (sq_nonneg _) (toll_nn ..)) ?_
    ((charge_exact i).mul_left ((side n:ℝ)^2 * leak p n + |A|))
  intro w
  rw [toll,mul_left_comm (square i w)]
  apply mul_le_mul_of_nonneg_right _ (mul_nonneg (by unfold square;positivity) (shell_pos _).le)
  exact add_le_add_right (by split <;> simp) _

theorem profile_weight (hK : 0 < K) (x y : Site n) (i : Bool) :
    Summable (fun w => square i w * profile K x y w) := by
  refine Summable.of_nonneg_of_le (fun w => mul_nonneg (sq_nonneg _) (positive ..)) ?_
    ((charge_exact i).mul_left (ceiling K))
  intro w
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (cost hK le_rfl x y w) (sq_nonneg _)

end Horizon
end Plaquette
