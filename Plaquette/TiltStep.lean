module

public import Plaquette.TiltLinear
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Exact one-step evolution with sources, with all constants and both the linear and the quadratic costs. -/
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

def sourceBudget (h M N : ℝ) := 2*(chargeUp h * (M+N))
def sourceCost (D : Background n) (b s h r M N : ℝ) :=
  firstCost D b s h r M N + quadRate r b * (sourceBudget h M N)^2

variable {ρ : ℝ} (c : Setup n s h j k b r ρ)
    (g : v.Live s h j r M) (a : D.CanLift s h j) (u : Sized s (h/2) j r G N)
    (he : enough b r 1 (sourceBudget h (globalFee M v.t) N))
include c g a u he

theorem Setup.biased (m : D.Matches s j (v.raw j) G) :
    let p := D.tilted s h j k v G
    p.amount j k ≠ 0 ∧ read j G = p.amount j k * read k (p.next j k) ∧
    Sized s (h/2) k r (p.next j k) (sourceCost D b s h r (globalFee M v.t) N) := by
  obtain ⟨q,hq⟩ := g.good
  obtain ⟨w,hw⟩ := u
  have hv := c.tilted_grant hq g.ready a hw
  have hl := (c.tilted_payment hq g.ready hw).double
  refine ⟨hv.nonzero c.wide c.heavy hl he,read_step (hv.update c.wide c.heavy hl he),?_⟩
  exact (c.tilted_linear hq g.ready a hw m).add (hv.tail c.wide c.heavy hl he)

omit u he in
theorem Setup.lifted (m : D.Matches s j (v.raw j) G) (hd : 1 ≤ D.radius) :
    D.Matches s k ((v.advance j k).raw k) ((D.tilted s h j k v G).next j k) :=
  m.next a c.wide.toZoom hd (g.sym.isotropic k c.wide.patch g.good.support)

end Coarse
end Plaquette
