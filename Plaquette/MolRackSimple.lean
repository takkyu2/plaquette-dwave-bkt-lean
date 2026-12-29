module

public import Plaquette.MolRacks
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! No duplicate unordered plate pair, including edges that share one vertex. -/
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

variable (G : RouteMap V E) (S : Shifts J O)

omit [Fintype J] [Fintype κ] [DecidableEq κ] in
theorem ends_image (p : Line V J κ) : p.plates.image Prod.fst = p.ends := by
  simp [Line.plates,Line.ends]

omit [DecidableEq E] [DecidableEq O] in
theorem hinges_distinct (h : Family M) (l : Levels) (U d γ lam : ℝ) (w : V → ℂ)
    (z : E → ℂ) (A : Finset V) (D : Finset E) :
    Function.Injective fun i => (circuit G S h l U d γ lam w z A D i).plates := by
  intro a b hab
  dsimp only at hab
  have he := congrArg (Finset.image Prod.fst) hab
  simp only [ends_image,circuit_ends] at he
  have h₁ : (circuit G S h l U d γ lam w z A D a).start ∈
      (circuit G S h l U d γ lam w z A D b).plates := by rw [← hab]; simp [Line.plates]
  have h₂ : (circuit G S h l U d γ lam w z A D a).finish ∈
      (circuit G S h l U d γ lam w z A D b).plates := by rw [← hab]; simp [Line.plates]
  have hn (v : V) (e : E) : ({v}:Finset V) ≠ G.ends e := by
    intro he
    have hc := congrArg Finset.card he
    rw [RouteMap.ends,card_pair (G.diff e),card_singleton] at hc
    contradiction
  rcases a with ⟨⟨v,i⟩⟩ | ⟨⟨e,o,i⟩⟩ <;> rcases b with ⟨⟨u,p⟩⟩ | ⟨⟨f,k,t⟩⟩
  · have hl : v = u := Subtype.ext (by simpa [contacts] using he)
    subst u
    simp only [circuit,internal,pencil,Line.plates,mem_insert,mem_singleton,Prod.mk.injEq,
      true_and] at h₁ h₂
    rw [Intra.same h₁ h₂]
  · exact (hn v f he).elim
  · exact (hn u e he.symm).elim
  have hf : e = f := Subtype.ext (G.inj he)
  cases hf
  have ha : G.src e ≠ G.dst e := G.diff e
  simp only [circuit,external,pencil,Line.plates,mem_insert,mem_singleton,Prod.mk.injEq,ha,
    Ne.symm ha,true_and,false_and,or_false,false_or] at h₁ h₂
  subst t
  rw [S.free i h₂]

end Cellar.Wire
end Mol
end Plaquette
