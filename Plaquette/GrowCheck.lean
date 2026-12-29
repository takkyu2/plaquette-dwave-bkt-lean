module

public import Plaquette.GrowTail
public import Plaquette.GrowEndCost
public import Plaquette.CoatFloor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Uniform calibration for all windings whose electronic exponential weight can compete with inverse side length. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Horizon
open Filter Topology Harmonic Test Height Coarse Coarse.Background
variable {n d m k : ℕ} {u w : Winding} {U V ε a z : ℝ}

open Coarse.Choices Seed.Coat
def near (n : ℕ) (w : Winding) := Real.exp (size w) < (side n:ℝ)

theorem reaches (w : Winding) : ∀ᶠ n : ℕ in atTop, near n w := by
  obtain ⟨N,hN⟩ := exists_nat_gt (Real.exp (size w))
  filter_upwards [eventually_ge_atTop N] with n hn
  exact hN.trans_le (by exact_mod_cast show N ≤ side n by unfold side;omega)

def Tune (n : ℕ) (a ε : ℝ) :=
  ∃ j, (∀ w, near n (twice w) → shortBand n j w) ∧ ∀ F : Errors n,
    Inputs F → Seed.Coat.budget a F → Symm F →
      ∃ z ∈ Theta.interval a, Check a ε j F z (exactSum a)

theorem tuning (ha : Big a) :
    ∃ E : ℕ → ℝ, Tendsto E atTop (𝓝 0) ∧ (∀ n, 0 ≤ E n) ∧ ∀ᶠ n : ℕ in atTop, Tune n a (E n) := by
  obtain ⟨d,hd⟩ := ha.dyadic
  have hu : 0 ≤ Choices.tiny a := (ha.power (-2020)).pos
  have hv : 0 ≤ Choices.other a := (ha.power (-1740)).pos
  refine ⟨_,(error_zero d (Choices.tiny a) (Choices.other a)).comp (deep hd.large),?_,?_⟩
  · intro n; simp only [Function.comp_apply,error,Scale.width]; positivity
  filter_upwards [band hd.large, fits hd.large hu hv] with n hn h
  refine ⟨_,?_,fun F hf hb hs => hf.compare hb hs hd h.1 h.2⟩
  intro w hw
  refine hn w (lt_of_le_of_lt (Real.exp_le_exp.mpr ?_) hw)
  rw [size_twice]
  unfold size
  linarith [abs_nonneg (w true:ℝ),abs_nonneg (w false:ℝ)]

end Horizon
end Plaquette
