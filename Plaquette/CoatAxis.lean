module

public import Plaquette.CoatPass
public import Plaquette.Power
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Only a small, local correction to the fixed Gaussian is needed in the even sectors. Explicit constants for the two original Gibbs observables. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Seed
open scoped Classical
open Matrix Finset Test Polymer Coarse
open Height hiding flat
variable {n j k : ℕ} {X Y : Label n} {o x y : Site n} {s h b p q r : ℝ}
    {I J : Flow n} {ψ φ : Face n} {m : Site n → ℤ}

namespace Coat
open Pool Coarse.Choices Harmonic Filter Topology
variable {a z t l d ε : ℝ} {i N M : ℕ} {w : Winding} {π₀ : Picture n}

open PairLimit Flux
variable {P I E : Type} [Fintype P] [DecidableEq P] [Fintype I] [Fintype E]
variable {c : Cell P I E} {β K : ℝ} {k₀ : ℕ → Option ℕ}
    {D : ℕ} {u v : ℕ → Fin 4 → P} {x₀ y₀ : ∀ n, Site n}

def amplitude (p a K : ℝ) := least p * (K/4 * Real.exp (-2/(2*a^2)) / 2)

theorem amplitude_pos (p a : ℝ) (hK : 0 < K) : 0 < amplitude p a K := by
  unfold amplitude least;positivity

theorem exponent_pos (ha : Big a) : 0 < exponent a := by
  have := ha.pos
  unfold exponent;positivity

theorem LiftsAt.pair (hk : ∀ n, valid (Mode n P) (k₀ n))
    (hβ : 0 ≤ β) (hK : 0 < K) (ha : Big a)
    (ho : Vanishes (fun n => pairRatio c (k₀ n) β (u n) (v n) (x₀ n) (y₀ n)))
    (h : LiftsAt a K D (fun n => pairRatio c (k₀ n) β (u n) (v n) (x₀ n) (y₀ n))) :
    ∀ᶠ n in atTop, amplitude (bare c β) a K * (1+(D:ℝ))^(-exponent a) <
      corr c (k₀ n) β (u n) (v n) (x₀ n) (y₀ n) ∧
      |corr c (k₀ n) β (u n) (v n) (x₀ n) (y₀ n)| ≤
        (1+(R (y₀ n-x₀ n):ℝ))^(-eta c β) := by
  have hl := pair_positive c k₀ hk hβ u v x₀ y₀ ho (reward_pos a hK 0 D) (h.covers ha hK 0)
  filter_upwards [hl] with n hn
  refine ⟨lt_of_eq_of_lt ?_ hn,power_bound c (hk n) hβ _ _ _ _⟩
  have he : tally 0 = 2 := by norm_num [tally,Fintype.sum_bool]
  rw [reward,he,floorPrice,amplitude,exponent]
  ring

theorem LiftsAt.axis (hk : ∀ n, valid (Mode n P) (k₀ n))
    (hβ : 0 < β) (ha : Big a) (ho : Vanishes (PairLimit.empty (β:=β) c k₀))
    (h : LiftsAt a 1 0 (PairLimit.empty (β:=β) c k₀)) (i : Bool) :
    ∀ᶠ n in atTop, least (bare c β) * (reward a 1 1 0 / 2) <
        β * stiffness c n (k₀ n) β i :=
  response_positive c k₀ hk hβ i ho 1 rfl (reward_pos a zero_lt_one _ _) (h.covers ha zero_lt_one 1)

end Coat

end Seed
end Plaquette
