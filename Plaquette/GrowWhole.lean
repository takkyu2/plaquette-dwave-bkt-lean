module

public import Plaquette.GrowSeal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Extending a finite-band relative estimate to all electronic windings. No sign hypothesis on any tail coefficient. -/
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

variable {f : Winding → ℝ}

def allowance (p M α : ℝ) := scalePrice p + α * ceiling M

def Close (p M α ε K : ℝ) (x y : Site n) (f : Winding → ℝ) :=
  ∀ w, |gain K x y * f w - α * profile K x y w| ≤
    α * deviation ε (leak p n) * profile K x y w + toll p (allowance p M α) n w

theorem close_all (hK : 1344000 ≤ K) (hM : K ≤ M) (ha : 0 ≤ α) (hε : 0 ≤ ε)
    (ht : ∀ w, |f w| ≤ scalePrice p * Real.exp (-2*size w))
    (ho : ∀ w ∉ Set.range twice, |f w| ≤ leak p n)
    (hd : ∀ w, near n (twice w) → |gain K x y * f (twice w) - α * wind K x y w| ≤
      α * deviation ε (leak p n) * wind K x y w + gain K x y * leak p n) :
    Close p M α ε K x y f := by
  have hk : 0 < K := by linarith
  have hv := gain_le hK x y
  have hv' := (gain_pos K x y).le
  have hl := leak_pos p n
  intro w
  by_cases h : near n w
  · have hp := (mul_le_mul_of_nonneg_right hv hl).trans (nearby h p (allowance p M α))
    by_cases he : w ∈ Set.range twice
    · obtain ⟨u,rfl⟩ := he
      rw [marked]
      exact (hd u h).trans (add_le_add le_rfl hp)
    rw [unmarked _ _ _ he,mul_zero,sub_zero,mul_zero,zero_add,abs_mul,abs_of_nonneg hv']
    exact (mul_le_mul_of_nonneg_left (ho _ he) hv').trans hp
  have hh : 0 ≤ α * deviation ε (leak p n) * profile K x y w := by
    have := positive K x y w
    unfold deviation
    positivity
  refine (abs_sub ..).trans (le_trans ?_ ((remote h p (allowance p M α)).trans
    (le_add_of_nonneg_left hh)))
  rw [allowance,add_mul,abs_of_nonneg (mul_nonneg ha (positive ..)),mul_assoc]
  exact add_le_add (outside h (ht _) hv' hv) (mul_le_mul_of_nonneg_left (cost hk hM x y w) ha)

end Horizon
end Plaquette
