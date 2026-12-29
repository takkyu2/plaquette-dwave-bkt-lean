module

public import Plaquette.SlopePrice
public import Plaquette.SlopeLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! The curvature of the limiting excess free energy agrees with the thermodynamic stiffness. -/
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

def axis (i : Bool) : ℝ × ℝ := if i then (0,1) else (1,0)

theorem restrict_price (G : Cell P I E) (n : ℕ) (k : Option ℕ) (β : ℝ) (i : Bool) :
    shifted (Wake.price G n k β) (axis i) (0,0) =
      fun t => free G n k β i t - Wake.price G n k β 0 0 := by
  funext t
  cases i <;> simp [shifted,axis,Wake.price,Wake.zRatio,Wake.ray,free,phaseZ,twistedTrace]

theorem measured (G : Cell P I E) (n : ℕ) (k : Option ℕ) (β : ℝ) (i : Bool) :
    part 2 (shifted (Wake.price G n k β) (axis i)) (0,0) 0 = stiffness G n k β i := by
  have h : deriv (fun t => free G n k β i t - Wake.price G n k β 0 0) =
      deriv (free G n k β i) := funext fun _ => deriv_sub_const _
  rw [part,restrict_price,iteratedDeriv_succ,iteratedDeriv_one,h,stiffness]

theorem restrict_plane (hK : 0 < K) (β : ℝ) (i : Bool) :
    plane β K (axis i) (0,0) = SpinWave.shift β K := by
  funext t
  cases i <;> simp [plane,axis,shift_zero β hK]

variable {j : ℕ → Option ℕ} {v κ : ℕ → ℝ} {φ : ℕ → ℕ}
    (hK : 0 < K) (hβ : 0 < β)
    (hv : Tendsto v atTop (𝓝 0)) (hκ : Tendsto κ atTop (𝓝 K))
    (hh : ∀ᶠ i in atTop, valid (Mode (φ i) P) (j (φ i)) ∧
        Controls G (j (φ i)) β (φ i) (κ i) (5*v i))

include hK hβ hv hκ hh in
theorem report {i : Bool}
    (hs : Tendsto (fun n => stiffness G (φ n) (j (φ n)) β i) atTop (𝓝 (variance K / β))) :
    Result.Smooth (fun n => Wake.price G (φ n) (j (φ n)) β) β K := by
  refine ⟨?_,fun r d => (price_jet hK hβ hv hκ hh d (r+1)).result⟩
  have hd := (price_jet hK hβ hv hκ hh (axis i) (1+1)).result.1 (0,0) 0
  rw [part,restrict_plane hK,iteratedDeriv_one] at hd
  have ht := (price_jet hK hβ hv hκ hh (axis i) (2+1)).result.2.2.tendsto_at (0,0)
  simp only [measured] at ht
  have he := tendsto_nhds_unique ht hs
  rw [part,restrict_plane hK,iteratedDeriv_succ,iteratedDeriv_one] at he
  rw [← he]
  exact hd.hasDerivAt

end Slope
end Plaquette
