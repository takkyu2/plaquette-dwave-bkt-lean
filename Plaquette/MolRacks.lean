module

public import Plaquette.MolPencilOuter
public import Plaquette.Racks
public import Plaquette.MolPencilEnds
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
namespace Mol
open scoped Plaquette.Seven
open Plaquette.Cellar
open Plaquette.Cellar.Wire

namespace Cellar.Wire
open Matrix NormedSpace Tensor Plaquette.Lattice Crown Filter Topology Plaquette.Mol.Cellar.Duo Beads
open scoped Matrix.Norms.L2Operator
variable {V E O J κ : Type} [DecidableEq V] [DecidableEq E] [DecidableEq O] [DecidableEq J]
  [Fintype J] [Fintype κ] [DecidableEq κ]
  {l : Levels} {d U γ β g r a b lam R : ℝ} {M : V → Tag J → Rep κ} {h : Family M}
  {A T : Finset V} {D I : Finset E} {v u : V} {e f : E} {z : E → ℂ} {w : V → ℂ}

structure Shifts (J O : Type) where
  image : O → Equiv.Perm (Tag J)
  free : ∀ j, Function.Injective fun o => image o j

  kind : O → Bool
  cross : ∀ o (i : Tag J), orient i.1 (image o i).1 = kind o
  flip : Equiv.Perm O
  swap : ∀ o, kind (flip o) = !kind o

variable (G : RouteMap V E) (S : Shifts J O)

omit [DecidableEq J] [Fintype J] [DecidableEq O] in
theorem balanced [Fintype O] (l : Levels) :
    (∑ o, Jw l (S.kind o)) = Fintype.card O * (rates l).J := by
  have u : (∑ o, Jw l (S.kind o)) + (∑ o, Jw l (S.kind o)) =
      ∑ _o : O, (2:ℝ) * (rates l).J := by
    conv_lhs => rhs; rw [← Equiv.sum_comp S.flip]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun o _ => ?_
    rw [S.swap]
    cases S.kind o <;> simp [Jw,Seven.Prism.Couplings.Jw] <;> ring
  rw [sum_const,card_univ,nsmul_eq_mul] at u
  linarith only [u]

abbrev Hinge (A : Finset V) (D : Finset E) (J O : Type) [Fintype J] :=
  (↥A × Edge J) ⊕ (↥D × O × Tag J)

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
end Mol
end Plaquette
