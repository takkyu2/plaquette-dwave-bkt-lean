module

public import Plaquette.MolLoomOff
public import Plaquette.MolLoomLocal
public import Plaquette.MolLoomCost
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Check all hypotheses of the regional estimate directly on the interacting plate terms. -/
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

def terms (h : Family M) (l : Levels) (U d : ℝ) (G : E → Line V J κ) :
    Terms V E (κ × Bool) where
  core v := realCopy κ (core (M v) l U d)
  P i := double κ ((G i).cut h l)
  Z i := double κ ((G i).Z M l U d)
  T i := double κ ((G i).T M)
  O i := double κ ((G i).O M l)
  low i := double κ (G i).ideal
  rest i := double κ (G i).surplus

structure Chart (h : Family M) (l : Levels) (U d K L : ℝ) (A : Finset V)
    (G : E → Line V J κ) (m : ℕ) : Prop where
  matchL : Matches l U d
  pair : ∀ e, (G e).Ready h l U d K L
  pos : 0 ≤ K
  pos' : 0 ≤ L
  inside : ∀ e, (G e).ends ⊆ A
  unique : Function.Injective fun e => (G e).plates
  incident : ∀ v, (Beads.incident univ (fun e => (G e).ends) v).card ≤ m

namespace Chart
variable (ctl : Chart h l U d K L A G m)
include ctl

omit [Fintype V] [DecidableEq E] in
theorem plan : Plan A (fun i => (G i).ends) m := by
  refine ⟨ctl.inside,fun i => ⟨_,(G i).ends_west⟩,fun i => ?_,ctl.incident⟩
  exact (card_insert_le ..).trans (by simp)

omit [DecidableEq E] in
theorem control [Nonempty κ] : Control (terms h l U d G) A
    (fun i => (G i).ends) m (allowance J K L) L where
  toPlan := ctl.plan
  pos := (allowance_pos J ctl.pos ctl.pos').le
  pos' := ctl.pos'
  core _ := core_allowance ctl.pos ctl.pos' ctl.matchL _
  size i := by
    have he := ctl.pair i
    exact ⟨he.bleed ctl.pos' (rotor_cost he.apart ctl.matchL),
      he.bleed ctl.pos' ((short_beam _ _).trans (by norm_num)),
      he.bleed ctl.pos' (crossing_cost he.apart l),he.budget⟩
  distant i j hd := by
    have he := ctl.pair i
    have hf := ctl.pair j
    refine ⟨he.detached ctl.matchL (hf.z_here ctl.matchL) hd,
      he.detached ctl.matchL ((G j).t_here h) hd,?_,?_⟩
    · have ht := he.detached ctl.matchL hf.y_here hd
      rw [Line.Y_eq] at ht
      exact ht
    have ht := he.detached ctl.matchL hf.region hd
    rw [Line.level,map_add] at ht
    exact ht
  away i v hv := (ctl.pair i).detached ctl.matchL (core_here h (mem_singleton_self v) l U d)
    (by simp [hv])
  project i := realCopy_proj (gates_proj h l _)
  first i := (ctl.pair i).first ctl.matchL (ctl.inside i)
  clears i := (ctl.pair i).clears
  off i j hij := by
    have hh := (ctl.pair i).off (ctl.pair j) ctl.matchL (fun k => hij (ctl.unique k))
    dsimp only at hh
    rw [Line.Y_eq] at hh
    exact hh
  diag i := by
    have hh := (ctl.pair i).diag ctl.matchL
    dsimp only at hh
    rw [Line.Y_eq] at hh
    exact hh
  exc μ hμ := by
    obtain ⟨q,hq,hk,hh⟩ := expenses h ctl.matchL hμ A
    exact ⟨q,hq,(mul_le_mul_of_nonneg_right (show Local.gap ≤ Mol.gap by norm_num [Local.gap,Mol.gap])
      (sum_nonneg fun i _ => hq i)).trans hk,fun i => hh _ (ctl.inside i)⟩

end Chart

end Wire

end Cellar
end Mol
end Plaquette
