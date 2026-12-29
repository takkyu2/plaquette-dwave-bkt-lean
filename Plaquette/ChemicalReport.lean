module

public import Plaquette.PhaseReport
public import Plaquette.Bandwidth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! The grand canonical window contains a symmetric interval of radius 12 times the square of the hopping. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Result
open Filter Topology
set_option synthInstance.maxSize 4096

open Local
variable {l : Levels} {U d δ : ℝ}

theorem chemical_center (hl : Matches l U d) : Crossing U d l.X l.Y := by
  refine ⟨hl.xlo,hl.xhi,hl.ylo,hl.yhi,?_,?_⟩
  · linear_combination (l.X*(l.X+U)-4*d^2)*hl.s1 + 2*(l.X+2*d)*hl.s0 +
      2*(l.X+U+2*d)*hl.s2
  linear_combination l.Y*(l.Y+2*U)*hl.b1 + 3*(l.Y+2*U)*hl.b0 + l.Y*hl.b2

theorem detuning (hl : Matches l U d) (h : |δ| ≤ 12) (g : ℝ) :
    ∃ γ : ℝ, |γ| ≤ 201/500 ∧ potential l U d g γ = (l.X-l.Y)/2 + δ*g^2 := by
  have hb : |bias l U d| ≤ 3 := by
    rw [bias,abs_le]
    constructor <;> linarith only [hl.bound22.1,hl.bound22.2,hl.bound44.1,hl.bound44.2]
  have hp : 69 < J l U d + anis l U d := by linarith only [hl.exchange.1,hl.exchange.2.1]
  have hn : 0 < J l U d + anis l U d := by linarith only [hp]
  let γ := (2*δ-bias l U d)/(J l U d + anis l U d)
  refine ⟨γ,?_,?_⟩
  · unfold γ
    rw [abs_div,abs_of_pos hn,div_le_iff₀ hn,abs_le]
    constructor <;> linarith only [hp,(abs_le.mp hb).1,(abs_le.mp hb).2,
      (abs_le.mp h).1,(abs_le.mp h).2]
  have he : γ*(J l U d + anis l U d) = 2*δ-bias l U d := div_mul_cancel₀ _ hn.ne'
  rw [potential,mu,detune,he]
  ring

end Result
end Plaquette
