module

public import Plaquette.MolPencilTags
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The inter-cell interpolation retains the longitudinal terms and the scalar shift. -/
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

def eventPair (h : Family M) (l : Levels) (v u : V) (i j : Tag J) (c : Fin 6) :=
  tint κ (onTag h l v i (send c) * onTag h l u j (receive c))

def across (h : Family M) (l : Levels) (_U _d γ : ℝ) (v u : V) (i j : Tag J) (z : ℂ) :=
  ∑ c, chargePrice l (orient i.1 j.1) γ z c • eventPair h l v u i j c

def external (h : Family M) (l : Levels) (U d γ lam : ℝ) (v u : V) (i j : Tag J) (z w : ℂ) :=
  pencil (v,i) (u,j) (lam * Intra.unitJ J) z w
    ((-outside l (orient i.1 j.1) γ) • (1:CM κ)) (across h l U d γ v u i j z)

section
omit [Fintype V]
theorem across_cut (h : Family M) (l : Levels) (U d γ : ℝ) (hv : v ≠ u)
    (i j : Tag J) (z : ℂ) :
    ((-outside l (orient i.1 j.1) γ) • (1:CM κ) + tilt (M u j) z (link (M v i) (M u j) l U d)) *
      tint κ (gates h l {v,u}) = across h l U d γ v u i j z := by
  have he := congrArg (· * tint κ (gates h l {v,u})) (six (h.cross hv i j) l U d γ z)
  simp only [sub_mul,Matrix.smul_mul,Finset.sum_mul,← map_mul,bed_cut,active,columns_cut h l hv,between,h.side] at he
  rw [add_mul,Matrix.smul_mul,one_mul,neg_smul,neg_add_eq_sub]
  exact he

theorem external_ok [Nonempty κ] [Nonempty J] (h : Family M) (hl : Matches l U d)
    (hγ : |γ| ≤ 201/500) (hlam : |lam| ≤ 2) (hz : |z.re| ≤ 2) (hw : ‖w'‖ ≤ R^2)
    (hv : v ≠ u) (i j : Tag J) :
    (external h l U d γ lam v u i j z w').Ready h l U d (highRate R) flat := by
  refine pencil_ready hl (by simp [hv]) ?_ hz hw ((Here.same ..).scale _) ?_ ?_
    (across_cut h l U d γ hv i j z)
  · rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Intra.unit_cost J)).trans hlam
  · apply Here.sum
    intro k _
    apply Here.scale
    rw [eventPair,map_mul]
    exact (full_here h (by simp) l _).mul (full_here h (by simp) l _)
  rw [norm_smul,Real.norm_eq_abs,abs_neg,norm_one,mul_one]
  exact (adjust_cost l (orient i.1 j.1) hγ).trans (le_add_of_nonneg_left (by unfold taxPrice; positivity))

end

end Wire

end Cellar
end Mol
end Plaquette
