module

public import Plaquette.MolLoomPower
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Uniform low-energy price for the hybrid electron interpolation. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open scoped Plaquette.Seven
open Plaquette.Cellar
open Plaquette.Cellar.Wire

namespace Cellar
open Matrix NormedSpace Tensor Plaquette.Lattice Crown Filter Topology
open scoped Matrix.Norms.L2Operator
variable {ι κ α : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

variable {J : Type} [Fintype J] [DecidableEq J]
open scoped Kronecker

variable {l : Levels} {d U : ℝ}

variable {M : Tag J → Rep κ} {i j : Tag J} {A B : Op Orb} {X Y : Sq κ}

open Beads
variable {r t q γ w a b c u v s δ ε : ℝ} {p n : ℕ} {f : ℕ → Tag J}
  {D : Finset (Tag J)} {Y₁ Y₂ : Double J} {z : Seen (Tag J)}
  {E : Corner (Deck J) κ} {H : Sq κ}

variable {β g : ℝ}

namespace Wire
variable {D F : Rep κ} {z w' : ℂ} {C Z : CM κ}

open Plaquette.Mol.Cellar.Duo
variable {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
  {s t : Finset V} {v u : V} {M : V → Tag J → Rep κ}


open Beads.Region
variable {A : Finset V} {x y : E → Slot V J} {i j : E}
  {m : ℕ} {K L : ℝ}

open Plaquette.Mol.Cellar.Wire.Line
variable [Fintype V]
variable {h : Family M} {G : E → Line V J κ}

variable {x y : Slot V J} {B H : CM κ} {R lam : ℝ} {i j : Tag J}

def lowRate := (taxPrice + 806) + wirePrice*6400
def flat := 4*lowRate
def highRate (R : ℝ) := R^2*2 + R^4*(4*(lowRate+lowRate))

theorem lowRate_pos : 0 < lowRate := by
  have := wirePrice_pos
  unfold lowRate taxPrice
  positivity

theorem flat_pos : 0 < flat := mul_pos (by norm_num) lowRate_pos

theorem highRate_nonneg (R : ℝ) : 0 ≤ highRate R := by
  have := lowRate_pos
  unfold highRate
  positivity

theorem link_short (ha : Apart D F) (hl : Matches l U d) :
    ‖link D F l U d‖ ≤ 6400 := by
  rw [link,← neg_neg ((push D F l) _),← move_exchange ha hl,norm_neg]
  exact (product_le (product_le (short (bed_ok ha l)) (short_beam D F))
    (move_cost ha hl)).trans (by norm_num)

theorem cx_mul (ha : ‖H‖ ≤ a) (hb : ‖B‖ ≤ b) :
    ‖H*B‖ ≤ a*b := (norm_mul_le _ _).trans (mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha))

theorem cx_add (ha : ‖H‖ ≤ a) (hb : ‖B‖ ≤ b) :
    ‖H+B‖ ≤ a+b := (norm_add_le _ _).trans (add_le_add ha hb)

theorem cx_scale {𝕜 : Type} [NormedField 𝕜] [NormedSpace 𝕜 (CM κ)] {x : 𝕜}
    (ha : ‖x‖ ≤ a) (hb : ‖B‖ ≤ b) : ‖x • B‖ ≤ a*b := by
  rw [norm_smul]
  exact mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha)

omit [Fintype V] [DecidableEq V] in
theorem field_short [Nonempty κ] (ha : Apart D F) (hl : Matches l U d)
    (hz : |z.re| ≤ 2) (hH : ‖H‖ ≤ taxPrice+806) (A : Finset V) :
    ‖(H+tilt F z (link D F l U d)) * tint κ (gates h l A)‖ ≤ lowRate := by
  exact (cx_mul (cx_add hH (tilted_norm F hz (link_short ha hl)))
    ((tint_short _).trans (short (gates_proj h l A)))).trans_eq (mul_one _)

end Wire

end Cellar
end Mol
end Plaquette
