module

public import Plaquette.MolLoomLine
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Local pencil norms with a separate budget for the polynomial radius. -/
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

namespace Line
variable {h : Family M} {e f : Line V J κ}

def allowance (J : Type) [Fintype J] (K L : ℝ) :=
  K * wirePrice * 800 + (L + K) + Fintype.card (Tag J) * blockPrice + 1

theorem allowance_pos (J : Type) [Fintype J] (h₁ : 0 ≤ K) (h₂ : 0 ≤ L) :
    0 < allowance J K L := by
  have := wirePrice_pos
  have := blockPrice_pos
  unfold allowance
  positivity

theorem crossing_cost (h : Apart D F) (l : Levels) : ‖crossing D F l‖ ≤ 800 := by
  have hv := short (bed_ok h l)
  have hb := short_beam D F
  exact (plus_cap (product_le hb hv) (product_le hv hb)).trans (by norm_num)

omit [DecidableEq J] in
theorem core_allowance (h₁ : 0 ≤ K) (h₂ : 0 ≤ L) (hl : Matches l U d) (M : Tag J → Rep κ) :
    ‖realCopy κ (core M l U d)‖ ≤ allowance J K L := by
  have := wirePrice_pos
  rw [realCopy,AlgHom.comp_apply,double_norm]
  refine ((tint_short _).trans (core_cost M hl)).trans ?_
  unfold allowance
  linarith only [h₁,h₂,mul_nonneg h₁ this.le]

variable [Nonempty κ]

theorem Ready.bleed (he : e.Ready h l U d K L) (h₂ : 0 ≤ L)
    {X : Sq κ} (hx : ‖X‖ ≤ 800) :
    ‖double κ (e.power • tilt (e.east M) e.z X)‖ ≤ allowance J K L := by
  have h₁ := (norm_nonneg _).trans he.short
  have hb := blockPrice_pos
  rw [double_norm,norm_smul]
  refine (mul_le_mul he.short (tilted_norm _ he.strip hx) (norm_nonneg _) h₁).trans ?_
  unfold allowance
  linarith only [h₁,h₂,mul_nonneg (Nat.cast_nonneg (α:=ℝ) (Fintype.card (Tag J))) hb.le]

omit [Nonempty κ] in
theorem Ready.budget (he : e.Ready h l U d K L) :
    ‖double κ e.ideal + double κ e.surplus‖ ≤ allowance J K L ∧
    ‖double κ e.surplus‖ ≤ allowance J K L ∧ ‖double κ e.ideal‖ ≤ L := by
  have h₁ := (norm_nonneg _).trans he.short
  have h₂ := (norm_nonneg _).trans he.low
  have ht : L+K ≤ allowance J K L := by
    have := mul_nonneg h₁ wirePrice_pos.le
    have hh : 0 ≤ (Fintype.card (Tag J):ℝ)*blockPrice :=
      mul_nonneg (by positivity) blockPrice_pos.le
    unfold allowance
    linarith
  have hh := (double_norm _).le.trans he.low
  have hv := (double_norm _).le.trans he.high
  exact ⟨(plus_cap hh hv).trans ht,hv.trans ((le_add_of_nonneg_left h₂).trans ht),hh⟩

end Line

end Wire

end Cellar
end Mol
end Plaquette
