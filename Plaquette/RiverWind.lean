module

public import Plaquette.DeltaSaddle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Interpolate the charge projection estimate against the joint winding tail. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace River
open Filter Topology Harmonic Horizon PairLimit Brook
variable {n d j : ℕ} {u w : Winding} {U V ε a z : ℝ}
  {K M p α b t L : ℝ} {x y : Site n} {i : Bool}
  {f g : Winding → ℝ} {A B C D F G : ℝ}

def price (p : ℝ) := 2*scalePrice p+1
def loss (p : ℝ) (n : ℕ) := price p / scale n^2

theorem positive (p : ℝ) : 0 < price p := by
  have := grant_pos p
  unfold price scalePrice least
  positivity

theorem loss_pos (p : ℝ) (n : ℕ) : 0 < loss p n := div_pos (positive p) (pow_pos (scale_pos n) _)

theorem scale_one (n : ℕ) : 1 ≤ scale n := by
  apply Real.one_le_rpow (by exact_mod_cast (show 1 ≤ side n by unfold side;omega))
  norm_num

def Paired (p : ℝ) (n : ℕ) (f g : Winding → ℝ) :=
  ∀ w, |f w - g w| ≤ loss p n * Horizon.shell w

theorem paired (hf : ∀ w, |f w| ≤ scalePrice p * Real.exp (-2*size w))
    (hg : ∀ w, |g w| ≤ scalePrice p * Real.exp (-2*size w))
    (he : ∀ w, Horizon.near n w → |f w-g w| ≤ 1/scale n^4) :
    Paired p n f g := by
  intro w
  have hs := scale_pos n
  have hp : 0 < scalePrice p := div_pos (grant_pos _) (Real.exp_pos _)
  have ht := Real.exp_pos (size w)
  rw [loss,Horizon.shell,neg_one_mul,Real.exp_neg,← div_eq_mul_inv]
  by_cases h : Real.exp (size w) < scale n^2
  · have hu : Horizon.near n w := by
      exact h.trans_le ((pow_le_pow_right₀ (scale_one n) (by decide : 2 ≤ 100)).trans_eq
        (scale_side n))
    refine (he _ hu).trans ?_
    rw [le_div_iff₀ ht]
    refine (mul_le_mul_of_nonneg_left h.le (by positivity : 0 ≤ 1/scale n^4)).trans ?_
    rw [show 1/scale n^4 * scale n^2 = 1/scale n^2 by field_simp]
    exact div_le_div_of_nonneg_right (by unfold price;linarith) (by positivity)
  have hh := (abs_sub ..).trans (add_le_add (hf w) (hg w))
  refine hh.trans ?_
  rw [← add_mul,show -2*size w = -(size w+size w) by ring,Real.exp_neg,Real.exp_add,
    ← div_eq_mul_inv,← div_div]
  exact div_le_div_of_nonneg_right ((div_le_div_of_nonneg_right (show scalePrice p + scalePrice p ≤ price p by unfold price;linarith) ht.le).trans
    (div_le_div_of_nonneg_left (positive p).le (by positivity) (le_of_not_gt h))) ht.le

end River
end Plaquette
