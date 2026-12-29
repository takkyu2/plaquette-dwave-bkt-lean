module

public import Plaquette.RatioLog
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Comparison of the extracted constants with and without prescribed sources, in a single exact step. -/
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

variable {ρ : ℝ} (c : Setup n s h j k b r ρ)
    (g : v.Live s h j r M) (a : D.CanLift s h j) (u : Sized s (h/2) j r G N)
    (he : enough b r 1 (sourceBudget h (globalFee M v.t) N))

theorem enough.sum (he : enough b r 1 (sourceBudget h M N)) (hr : 1 ≤ r)
    (hb : 0 ≤ b) (hl : 0 ≤ M+N) : crowd b*(M+N) ≤ 1/16 := by
  apply le_trans _ he
  have ht : 1 ≤ 3*r*1*(2*chargeUp h) :=
    one_le_mul_of_one_le_of_one_le (by linarith) (by linarith [chargeUp_le h])
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans (crowd_one hb))
  exact (le_mul_of_one_le_left hl ht).trans (le_of_eq (by unfold sourceBudget; ring))

include c g u he

theorem Setup.cash_log (D : Background n) :
    ∃ l : ℂ, (D.tilted s h j k v G).amount j k = Complex.exp l * v.takeOut j k ∧
      ‖l‖ ≤ 8*D.lossZone*(globalFee M v.t + N) := by
  obtain ⟨q,hq⟩ := g.good
  obtain ⟨w,hw⟩ := u
  have hl := (c.reference_fee hq g.ready).reduce c.one
  have hh := hl.add (hw.reduce c.one)
  change ∃ l : ℂ, (D.tilted s h j k v G).amount j k =
    Complex.exp l * (Background.reference j k v).amount j k ∧ _
  refine difference_log hh c.wide.toZoom (he.sum c.one c.wide.pos.le hh.base)
    (fun _ hX => c.tilted_fee hq g.ready hw D hX) ?_
    (fun _ _ hX => Background.tilted_cash s h k v G hX)
  intro X hX
  have hh₁ := ((c.reference_fee hq g.ready).good X hX).heat c.wide.scale_lt.le
  refine le_trans (b:=totalFee j v.t q X) ?_
    (le_add_of_nonneg_right (hw.good X hX).cost.nonneg)
  rw [Plan.cash]
  split
  · exact hh₁.cost.fixed_value c.pos.le
  rw [norm_zero]
  exact hh₁.cost.nonneg

end Coarse
end Plaquette
