module

public import Plaquette.SkyFreeze
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Uniform propagation on a disk by the scalar Schwarz lemma, without differentiating the local norms. -/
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

structure Valid (s h : ℝ) (j : ℕ) (r M : ℝ) (v : State n) : Prop where
  good : Sized s h j r v.F M
  sym : Spatial j v.F
  ready : v.t = 0 ∨ dial j ≤ 1

abbrev withBatch (v : State n) (F : Batch n) : State n := ⟨F,v.t⟩

structure Cloud (s h : ℝ) (j : ℕ) (r M R : ℝ) (v : State n) (w : ℂ → Batch n) : Prop where
  radius : 0 < R
  center : w 0 = v.F
  path : Route (disk R) j w
  atPoint : ∀ z ∈ disk R, Valid s h j r M (withBatch v (w z))

abbrev following (j k : ℕ) (v : State n) (w : ℂ → Batch n) (z : ℂ) :=
  freeze j k (w z) v.t (changeT j k v.F)

variable (u₀ : Setup n s h j k b r ρ) (g : Valid s h j r M v)
    (hc : Cloud s h j r M R v w) (hs : enough b r 1 (capacity M v.t))

include u₀ g

theorem Valid.round : Round j k v.F := g.sym.round k u₀.wide.patch g.good.support

theorem Valid.control : ‖delta j k v.F‖ ≤ axisCost h * M :=
  delta_le u₀ g.good (g.round u₀)

include hs
theorem Valid.solvent : Solvent j k v.F v.t := by
  obtain ⟨q,a⟩ := g.good
  have hd : (v.t:ℂ) = 0 ∨ dial j ≤ 1 :=
    g.ready.imp_left (fun hz => by rw [hz,Complex.ofReal_zero])
  have hr := u₀.grant a g.sym.even hd
  exact fun E he => (hr.room u₀.wide u₀.heavy (u₀.input a hd).double).nozero hs he

theorem Valid.advance (hu : grow b*ρ*M + quadRate r b * capacity M v.t ^ 2 +
    multiplierCost*(2*(axisCost h*M)*η) ≤ N)
    (hz : ‖delta j k v.F-z‖ ≤ 2*(axisCost h*M)*η) (u : ℝ) :
    Valid s h k r N ⟨freeze j k v.F v.t z,u⟩ := by
  have hd := g.ready.imp_left (fun h => show (v.t:ℂ) = 0 by rw [h,Complex.ofReal_zero])
  refine ⟨?_,(g.sym.next k v.t u₀.wide.patch g.good.support).add _,.inr u₀.wide.dial_le⟩
  refine ((u₀.remainder g.good g.sym.even hd hs).add
    (stripe_rates s r u₀.pos.le u₀.small u₀.wide.fits (.inr u₀.wide.dial_le)).sized).mono ?_
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left hz multiplierCost_pos.le)).trans hu


end Coarse.Sky
end Plaquette
