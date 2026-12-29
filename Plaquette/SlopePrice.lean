module

public import Plaquette.SlopeTrace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! After division by the untwisted trace, the logarithm has a uniform domain. -/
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

def plane (β K : ℝ) (d p : ℝ × ℝ) (t : ℝ) :=
  shift β K (p.1+t*d.1) + shift β K (p.2+t*d.2)

variable {j : ℕ → Option ℕ} {v κ : ℕ → ℝ} {φ : ℕ → ℕ}
    (hK : 0 < K) (hβ : 0 < β)
    (hv : Tendsto v atTop (𝓝 0)) (hκ : Tendsto κ atTop (𝓝 K))
    (hh : ∀ᶠ i in atTop, valid (Mode (φ i) P) (j (φ i)) ∧
        Controls G (j (φ i)) β (φ i) (κ i) (5*v i))

include hK hβ hv hκ hh in
theorem price_jet (d : ℝ × ℝ) (r : ℕ) :
    Jet r (fun i => shifted (Wake.price G (φ i) (j (φ i)) β) d) (plane β K d) := by
  obtain ⟨b,hb,hl⟩ := curve_floor hK
  have ht := (through hK hβ hv hκ hh d r).logarithm (mul_pos hb hb)
    (fun _ _ => mul_le_mul (hl _) (hl _) hb.le (curve_pos hK _).le)
  refine ((constant r (-β⁻¹)).product ht).congr ?_ ?_
  · filter_upwards [hh] with i hi
    funext p t
    exact (joint_log (G:=G) hi.1 β (p.1+t*d.1) (p.2+t*d.2)).symm
  funext p t
  simp only [Pi.mul_apply,logOf,productCurve,plane,SpinWave.shift,
    Real.log_mul (curve_pos hK _).ne' (curve_pos hK _).ne',mul_add]

end Slope
end Plaquette
