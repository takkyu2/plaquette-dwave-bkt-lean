module

public import Plaquette.Hybrid
public import Plaquette.EdgePacking
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A finite active vertex set with paired interactions. The incidence bound, not the number of vertices, controls local commutators. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Beads.Region
open Matrix NormedSpace Tensor Plaquette.Lattice Filter Topology
open scoped Matrix.Norms.L2Operator

variable {V E κ : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype κ] [DecidableEq κ]
  {A : Finset V} {s : E → Finset V} {d : ℕ} {M N g β : ℝ}

structure Plan (A : Finset V) (s : E → Finset V) (d : ℕ) : Prop where
  inside : ∀ i, s i ⊆ A
  used : ∀ i, (s i).Nonempty
  pair : ∀ i, (s i).card ≤ 2
  fan : ∀ v, (incident univ s v).card ≤ d

def contact (s : E → Finset V) (i : E) := Beads.star univ s i

omit [Fintype V] in
theorem not_near {i j : E} : j ∉ contact s i ↔ Disjoint (s i) (s j) := by
  simp [contact,mem_star]

omit [Fintype V] in
theorem Plan.count (h : Plan A s d) : Fintype.card E ≤ A.card*d := by
  have he : (univ : Finset E) ⊆ A.biUnion (incident univ s) := by
    intro i _
    obtain ⟨v,hv⟩ := h.used i
    exact mem_biUnion.mpr ⟨v,h.inside i hv,mem_incident.mpr ⟨mem_univ _,hv⟩⟩
  rw [← card_univ]
  exact (card_le_card he).trans (cover_count fun i _ => h.fan i)

omit [Fintype V] in
theorem Plan.near (h : Plan A s d) (i : E) : (contact s i).card ≤ 2*d :=
  (cover_count (s:=s i) (r:=incident univ s) (k:=d) (fun v _ => h.fan v)).trans
    (Nat.mul_le_mul_right d (h.pair i))

structure Terms (V E κ : Type) where
  core : V → Sq κ
  P : E → Sq κ
  Z : E → Sq κ
  T : E → Sq κ
  O : E → Sq κ
  low : E → Sq κ
  rest : E → Sq κ

namespace Terms
variable (G : Terms V E κ)

def base (A : Finset V) := ∑ v ∈ A, G.core v
def shift := ∑ i, G.Z i
def level (i : E) := G.low i + G.rest i
def R (i : E) := G.T i - G.O i
def Y (i : E) := G.T i - (1/2:ℝ) • G.O i
def W (i : E) := G.rest i + lie (G.Z i) (∑ j, G.Y j)
def energy (A : Finset V) (g : ℝ) := G.base A + g • (∑ i, G.T i) + g^2 • (∑ i, G.level i)

end Terms

structure Control (G : Terms V E κ) (A : Finset V) (s : E → Finset V) (d : ℕ)
    (M N : ℝ) : Prop extends Plan A s d where
  pos : 0 ≤ M
  pos' : 0 ≤ N
  core : ∀ v, ‖G.core v‖ ≤ M
  size : ∀ i, ‖G.Z i‖ ≤ M ∧ ‖G.T i‖ ≤ M ∧ ‖G.O i‖ ≤ M ∧
    ‖G.level i‖ ≤ M ∧ ‖G.rest i‖ ≤ M ∧ ‖G.low i‖ ≤ N
  distant : ∀ i j, Disjoint (s i) (s j) →
    Commute (G.Z i) (G.Z j) ∧ Commute (G.Z i) (G.T j) ∧
    Commute (G.Z i) (G.Y j) ∧ Commute (G.Z i) (G.level j)
  away : ∀ i v, v ∉ s i → Commute (G.Z i) (G.core v)
  project : ∀ i, Projection (G.P i)
  first : ∀ i, lie (G.Z i) (G.base A) = -G.O i
  clears : ∀ i, G.P i * G.R i = 0 ∧ G.R i * G.P i = 0
  off : ∀ i j, i ≠ j → G.P i * lie (G.Z i) (G.Y j) * G.P i = 0
  diag : ∀ i, G.P i * (G.rest i + lie (G.Z i) (G.Y i)) * G.P i = 0
  exc : ∀ μ, Law μ → ∃ q : V → ℝ, (∀ v, 0 ≤ q v) ∧
    Local.gap * ∑ v, q v ≤ μ (G.base A) ∧ ∀ i, μ (1-G.P i) ≤ ∑ v ∈ s i, q v

end Beads.Region
end Plaquette
