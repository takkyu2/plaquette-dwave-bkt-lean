module

public import Plaquette.SkyCloud
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Comparison with sources needs no reality of the reference. Keep remote constants identical. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Coarse.Sky
open scoped Classical
open Polymer Test
open Height hiding flat

variable {n j k d m : ℕ} {X Y : Label n} {o x y : Site n}
    {P Q : Packet n} {F G : Batch n} {i l : Bool} {t u : ℝ}
    {a s h b r M N ρ E R T U V : ℝ} {z : ℂ} {v : State n} {D₀ : Background n}

variable {S W : Set ℂ} {P₀ Q₀ : ℂ → Packet n} {c : ℂ → ℂ}
    {p : ℂ → Batch n} {f₀ : ℂ → ℂ}

variable {η : ℝ} {w : ℂ → Batch n}

variable {D : Background n}
variable (c₀ : Setup n s h j k b r ρ)
    (g : Valid s h j r M v) (a₀ : D.CanLift s h j) (u₀ : Sized s (h/2) j r G N)
    (he : enough b r 1 (sourceBudget h (globalFee M v.t) N))

include c₀ g u₀ he

theorem Valid.cash_log (D : Background n) :
    ∃ l : ℂ, (D.tilted s h j k v G).amount j k = Complex.exp l * v.takeOut j k ∧
      ‖l‖ ≤ 8*D.lossZone*(globalFee M v.t + N) := by
  obtain ⟨q,hq⟩ := g.good
  obtain ⟨w,hw⟩ := u₀
  have hl := (c₀.reference_fee hq g.ready).reduce c₀.one
  have hh := hl.add (hw.reduce c₀.one)
  change ∃ l : ℂ, (D.tilted s h j k v G).amount j k =
    Complex.exp l * (Background.reference j k v).amount j k ∧ _
  refine difference_log hh c₀.wide.toZoom (he.sum c₀.one c₀.wide.pos.le hh.base)
    (fun _ hX => c₀.tilted_fee hq g.ready hw D hX) ?_
    (fun _ _ hX => Background.tilted_cash s h k v G hX)
  intro X hX
  have hh₁ := ((c₀.reference_fee hq g.ready).good X hX).heat c₀.wide.scale_lt.le
  refine le_trans (b:=totalFee j v.t q X) ?_
    (le_add_of_nonneg_right (hw.good X hX).cost.nonneg)
  rw [Plan.cash]
  split
  · exact hh₁.cost.fixed_value c₀.pos.le
  rw [norm_zero]
  exact hh₁.cost.nonneg

include c₀ g a₀ u₀ he

theorem Valid.biased (m : D.Matches s j (v.raw j) G) :
    let p := D.tilted s h j k v G
    p.amount j k ≠ 0 ∧ read j G = p.amount j k * read k (p.next j k) ∧
    Sized s (h/2) k r (p.next j k) (sourceCost D b s h r (globalFee M v.t) N) := by
  obtain ⟨q,hq⟩ := g.good
  obtain ⟨w,hw⟩ := u₀
  have hv := c₀.tilted_grant hq g.ready a₀ hw
  have hl := (c₀.tilted_payment hq g.ready hw).double
  refine ⟨hv.nonzero c₀.wide c₀.heavy hl he,read_step (hv.update c₀.wide c₀.heavy hl he),?_⟩
  exact (c₀.tilted_linear hq g.ready a₀ hw m).add (hv.tail c₀.wide c₀.heavy hl he)


omit g u₀ he in
theorem Valid.follows (m₀ : D.Matches s j (v.raw j) G) (hd : 1 ≤ D.radius) :
    D.Matches s k ((basic j k v.F v.t).next j k) ((D.tilted s h j k v G).next j k) := by
  change D.Matches s k ((Background.reference j k v).next j k) _
  rw [Background.normal_form,Background.normal_form]
  intro Y _ hr ψ hu
  rw [Pi.add_apply,Pi.add_apply,map_add,
    Background.tilted_tail a₀ m₀ c₀.wide.toZoom hd hr hu,
    Background.tilted_linear a₀ m₀ c₀.wide.toZoom hd hr hu]


end Coarse.Sky
end Plaquette
