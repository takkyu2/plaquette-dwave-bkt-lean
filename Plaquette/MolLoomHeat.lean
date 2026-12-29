module

public import Plaquette.MolLoomChart
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A single bound for a tilted, marked region and arbitrary subsequent local insertions. -/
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

def exponent (M : V → Tag J → Rep κ) (l : Levels) (U d g β : ℝ) (A : Finset V)
    (G : E → Line V J κ) :=
  (-β) • ((∑ v ∈ A, tint κ (core (M v) l U d)) + ∑ i, (G i).total M g)

structure Controlled (M : V → Tag J → Rep κ) (A : Finset V) (X : CM κ) (r : ℝ)
    (S : Sq (κ × Bool)) : Prop where
  size : 2 * ‖S‖ ≤ A.card
  gain : ∀ μ, Law μ → μ (rot S 1 (double κ X)) ≤ A.card * r
  action : ∀ v C, Here M {v} C → ‖C‖ ≤ 1 → ‖rot S 1 (double κ C)‖ ≤ 3

def StableHeat (M : V → Tag J → Rep κ) (A : Finset V) (X : CM κ) (r : ℝ) :=
  ∃ S, Controlled M A X r S

omit [Fintype V] [DecidableEq E] in
theorem exponent_eq (h : Family M) (l : Levels) (U d g β : ℝ) (A : Finset V)
    (G : E → Line V J κ) :
    double κ (exponent M l U d g β A G) = (-β) • (terms h l U d G).energy A g := by
  simp only [exponent,Terms.energy,Terms.base,Terms.level,terms,Line.total,Line.level,
    sum_add_distrib,← smul_sum,map_sum,map_add,map_smul,realCopy,AlgHom.comp_apply]
  module

omit [Fintype V] [DecidableEq E] in
theorem Chart.here (c : Chart h l U d K L A G m) (β g : ℝ) :
    Here M A (exponent M l U d g β A G) :=
  ((Here.sum _ fun _ hv => core_here h hv ..).add
    (Here.sum _ fun i _ => ((c.pair i).whole _).more (c.inside i))).scale _

theorem rot_unit (X Y : Sq κ) (g : ℝ) : rot (g • X) 1 Y = rot X g Y := by
  rw [rot,rot,one_smul,neg_one_smul,neg_smul]

theorem Chart.stable [Nonempty κ] (c : Chart h l U d K L A G m)
    (hg : 0 ≤ g) (hu : g ≤ Region.cap m (allowance J K L)) (hb : 0 ≤ β) (ht : β*g^2 ≤ 2) :
    StableHeat M A (exponent M l U d g β A G) (Control.price m L) := by
  have hc := c.control
  have hh := small hc.pos hg hu
  refine ⟨g • (terms h l U d G).shift,?_,?_,?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hg,mul_comm g,← mul_assoc]
    exact hc.end_charge hh
  · intro μ hμ
    rw [rot_unit,exponent_eq h]
    exact hc.response hh hb ht μ hμ
  intro v C hC hn
  rw [rot_unit]
  refine hc.short hh (v:=v) ?_ ((double_norm _).le.trans hn)
  intro i hi
  have hv : v ∉ (G i).ends := fun hv => hi (mem_incident.mpr ⟨mem_univ i,hv⟩)
  exact (c.pair i).detached c.matchL hC (by simp [hv])

end Wire

end Cellar
end Mol
end Plaquette
