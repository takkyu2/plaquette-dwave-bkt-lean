module

public import Plaquette.GrowShape
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Comparing one electronic winding, including zero-sector normalization, without division by its possibly signed numerator. -/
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

def deviation (ε l : ℝ) := ε*(1+l)+l

theorem transfer {t U V W X Y l : ℝ} (hW : 0 ≤ W) (hK : 0 ≤ K) (hV : 0 ≤ V)
    (hε : 0 ≤ ε) (hc : |1-t| ≤ l) (hc' : |X-K*Y| ≤ l)
    (h : |Y-W*t| ≤ ε*(W*|t|)) (he : V*W=U) :
    |V*X - K*U| ≤ K*deviation ε l * U + V*l := by
  have ht : |t| ≤ 1+l := by
    rw [abs_le] at hc ⊢
    constructor <;> linarith
  have hu : |Y-W| ≤ deviation ε l * W := by
    rw [show Y-W=(Y-W*t)+W*(t-1) by ring]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul,abs_of_nonneg hW,abs_sub_comm t 1]
    refine (add_le_add (h.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ht hW) hε)) (mul_le_mul_of_nonneg_left hc hW)).trans_eq ?_
    unfold deviation;ring
  rw [← he, show V*X-K*(V*W) = V*K*(Y-W)+V*(X-K*Y) by ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul V (X-K*Y),abs_of_nonneg (mul_nonneg hV hK),abs_of_nonneg hV]
  refine (add_le_add (mul_le_mul_of_nonneg_left hu (mul_nonneg hV hK))
    (mul_le_mul_of_nonneg_left hc' hV)).trans_eq ?_
  ring

open Seed.Circuit
theorem physical {X Y Z : ℝ} (ha : 0 ≤ α) (hε : 0 ≤ ε)
    (h : Gap (Y:ℂ) (pay a z x y w * (Z:ℂ)) ε)
    (hc : |1-t*Z| ≤ leak p n) (he : |X-α*(t*Y)| ≤ leak p n) :
    let K := Theta.root a z ^ 2
    |gain K x y * X - α * wind K x y w| ≤
      α * deviation ε (leak p n) * wind K x y w + gain K x y * leak p n := by
  intro K
  refine transfer (norm_nonneg _) ha (gain_pos K x y).le hε hc he ?_ (gain_pay a z x y w)
  have ht := h.scale (t:ℂ)
  rw [mul_left_comm _ (pay _ _ _ _ _),Seed.Coat.norm_pay a z x y w,Gap,← Complex.ofReal_mul,
    ← Complex.ofReal_mul,← Complex.ofReal_mul,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg (norm_nonneg _)] at ht
  exact ht

end Horizon
end Plaquette
