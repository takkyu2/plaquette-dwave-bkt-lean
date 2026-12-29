module

public import Plaquette.SlopeUniform
public import Plaquette.DuplexLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! The microscopic partition ratio converges with all directional derivatives. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Slope
open Filter Topology PairLimit Height Harmonic Flux Horizon SpinWave
open scoped Classical
set_option synthInstance.maxSize 4096
variable {K L β a : ℝ} {n m : ℕ} {f g : Winding → ℝ}
  {P I E : Type} [Fintype P] [DecidableEq P] [Fintype I] [Fintype E]
  {G : Cell P I E} {k : Option ℕ}

def productCurve (K : ℝ) (d p : ℝ × ℝ) (t : ℝ) :=
  curve K (p.1+t*d.1) * curve K (p.2+t*d.2)

def shifted (F : ℝ → ℝ → ℝ) (d p : ℝ × ℝ) (t : ℝ) :=
  F (p.1+t*d.1) (p.2+t*d.2) - F 0 0

def ratio (G : Cell P I E) (k : Option ℕ) (β : ℝ) (n : ℕ) (d p : ℝ × ℝ) (t : ℝ) :=
  test G k β n (jointWave (p.1+t*d.1) (p.2+t*d.2))

variable {j : ℕ → Option ℕ} {v κ : ℕ → ℝ} {φ : ℕ → ℕ}
    (hK : 0 < K) (hβ : 0 < β)
    (hv : Tendsto v atTop (𝓝 0)) (hκ : Tendsto κ atTop (𝓝 K))
    (hh : ∀ᶠ i in atTop, valid (Mode (φ i) P) (j (φ i)) ∧
        Controls G (j (φ i)) β (φ i) (κ i) (5*v i))

include hK hβ hv hκ hh in
theorem through (d : ℝ × ℝ) (r : ℕ) :
    Jet r (fun i => ratio G (j (φ i)) β (φ i) d) (productCurve K d) := by
  let F := fun i => emptyW G (j (φ i)) β (φ i)
  have hu (w : Winding) : Tendsto (fun i => F i w) atTop (𝓝 (coeff K w)) := by
    have h₁ : Tendsto (fun i => F i w - coeff (κ i) w) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_abs_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun i => abs_nonneg _) ?_
        (show Tendsto (fun i => 5*v i) atTop (𝓝 0) by simpa using hv.const_mul 5)
      filter_upwards [hh] with i hi
      have hz := hi.2 _ (spot_test w)
      rw [test,spot_sum] at hz
      exact hz
    simpa only [sub_add_cancel,zero_add] using h₁.add (coeff_limit hK hκ w)
  have ht : ∀ᶠ i in atTop, Tail (grant (bare G β)) (F i) :=
    hh.mono fun _ hi => empty_tail G _ β hi.1 hβ.le
  have hs : Tail (grant (bare G β)) (coeff K) := fun w =>
    le_of_tendsto (hu w).abs (ht.mono fun _ h => h w)
  refine (hs.smooth ht hu d r 0).congr ?_ ?_
  · filter_upwards with i
    funext p t
    simp only [transform,wave_zero,ratio,test,F]
  funext p t
  rw [transform,wave_zero,target hK (joint_unit _ _),joint_mean hK]
  rfl

end Slope
end Plaquette
