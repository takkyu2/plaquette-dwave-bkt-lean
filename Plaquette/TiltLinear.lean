module

public import Plaquette.TiltOne
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The full comparison estimate for terms descending from a single input. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Coarse
open scoped Classical
open Polymer Test
open Height hiding flat

variable {n j k d : ℕ} {X Y : Label n} {o x y : Site n} {P Q : Packet n}
    {F : Batch n} {i l : Bool} {t : ℝ}

variable {s h b r M N : ℝ} {I : Flow n} {φ ψ : Face n} {U : Test.Z n}
    {T : Tagged n → ℂ}

variable {D : Background n} {G : Batch n} {v : State n} {Y₀ : Label n}
variable {ρ : ℝ} {q w : Label n → ℝ}
    (c : Setup n s h j k b r ρ) (g : Rates s h j r v.F q M)
    (hd : v.t = 0 ∨ dial j ≤ 1) (a : D.CanLift s h j)
    (u : Rates s (h/2) j r G w N)

def firstCost (D : Background n) (b s h r M N : ℝ) :=
  r⁻¹ * (grow b * N) + oneLoss b s h * (D.lossZone * N) + force h * (grow b * M)

include c g hd a u

theorem Setup.tilted_linear (m : D.Matches s j (v.raw j) G) :
    let p := D.tilted s h j k v G
    Sized s (h/2) k r (restrictTo j (p.left j k) + singleSite (p.direction j))
      (firstCost D b s h r (globalFee M v.t) N) := by
  have hp := c.reference_fee g hd
  have hv := (((u.pay.zoom c.wide.toZoom).scale (inv_pos.mpr c.rpos).le).add
    ((Background.near_local u.pay D c.fit k).scale c.lossPos)).add
    ((hp.pay.zoom c.wide.toZoom).scale (force_pos h).le)
  refine press_cost_slots (f:=allocated h (totalFee j v.t q)) c.wide.scale_lt.le c.one
    (fun X hx => c.stay_fee g hd a u m hx) (fun X hx o ho => c.shift_alloc g hd a hx ho G)
    (hv.lower ?_ ?_)
  · intro X hx
    apply mul_nonneg (charge_pos c.one _ _).le
    apply add_nonneg (c.stay_fee g hd a u m hx).cost.nonneg
    refine sum_nonneg fun o _ => ?_
    rw [funded]
    split
    · exact (c.shift_alloc g hd a hx (by assumption : valid j X o) G).cost.nonneg
    exact le_rfl
  exact fun X hx => c.one_price D hx (hp.good X hx).cost.nonneg (u.good X hx).cost.nonneg

end Coarse
end Plaquette
