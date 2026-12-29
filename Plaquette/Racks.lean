module

public import Plaquette.PencilOuter
public import Plaquette.PencilEnds
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The coarse oriented graph and the permutations of plate labels. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Cellar.Wire
open Matrix NormedSpace Tensor Plaquette.Lattice Crown Filter Topology Local Duo Beads
open scoped Matrix.Norms.L2Operator
variable {V E O J κ : Type} [DecidableEq V] [DecidableEq E] [DecidableEq O] [DecidableEq J]
  [Fintype J] [Fintype κ] [DecidableEq κ]
  {l : Levels} {d U γ β g r a b lam R : ℝ} {M : V → Tag J → Rep κ} {h : Family M}
  {A T : Finset V} {D I : Finset E} {v u : V} {e f : E} {z : E → ℂ} {w : V → ℂ}

structure RouteMap (V E : Type) [DecidableEq V] where
  src : E → V
  dst : E → V
  diff : ∀ e, src e ≠ dst e
  inj : Function.Injective fun e => ({src e,dst e}:Finset V)
  degree : ∀ B : Finset E, ∀ v, (Beads.incident B (fun e => {src e,dst e}) v).card ≤ 4

structure Shifts (J O : Type) where
  image : O → Equiv.Perm (Tag J)
  free : ∀ j, Function.Injective fun o => image o j

variable (G : RouteMap V E) (S : Shifts J O)
def RouteMap.ends (e : E) : Finset V := {G.src e,G.dst e}
def RouteMap.support (D : Finset E) := sites D G.ends
def RouteMap.Contains (A : Finset V) (D : Finset E) := ∀ e ∈ D, G.ends e ⊆ A

omit [DecidableEq E] in
theorem RouteMap.sparse (D : Finset E) : Sparse D G.ends :=
  ⟨fun i _ => card_pair (G.diff i),G.degree D⟩

omit [DecidableEq E] in
theorem RouteMap.contains (D : Finset E) : G.Contains (G.support D) D :=
  fun _ he _ hv => mem_biUnion.mpr ⟨_,he,hv⟩

omit [DecidableEq E] in
theorem RouteMap.sub {G : RouteMap V E} (hD : G.Contains A D) (hI : I ⊆ D) : G.Contains A I :=
  fun _ he => hD _ (hI he)

omit [DecidableEq E] in
theorem RouteMap.sup {G : RouteMap V E} (hD : G.Contains A D) (he : e ∈ D) :
    G.src e ∈ A ∧ G.dst e ∈ A := by
  exact ⟨hD _ he (by simp [ends]),hD _ he (by simp [ends])⟩

abbrev Hinge (A : Finset V) (D : Finset E) (J O : Type) :=
  (↥A × J × J) ⊕ (↥D × O × Tag J)

def circuit (h : Family M) (l : Levels) (U d γ lam : ℝ) (w : V → ℂ) (z : E → ℂ)
    (A : Finset V) (D : Finset E) : Hinge A D J O → Line V J κ
  | .inl p => internal h l U d γ p.1 (w p.1) p.2
  | .inr p => external h l U d γ lam (G.src p.1) (G.dst p.1) p.2.2 (S.image p.2.1 p.2.2)
      (z p.1) (w (G.src p.1) * w (G.dst p.1))

def contacts (G : RouteMap V E) (A : Finset V) (D : Finset E) :
    Hinge A D J O → Finset V
  | .inl p => {p.1.val}
  | .inr p => G.ends p.1

omit [DecidableEq E] [DecidableEq O] in
theorem circuit_ends (h : Family M) (l : Levels) (U d γ lam : ℝ) (w : V → ℂ) (z : E → ℂ)
    (A : Finset V) (D : Finset E) (i : Hinge A D J O) :
    (circuit G S h l U d γ lam w z A D i).ends = contacts G A D i := by
  cases i <;> simp [circuit,Line.ends,internal,external,pencil,contacts,RouteMap.ends]

end Cellar.Wire
end Plaquette
