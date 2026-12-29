module

public import Plaquette.GroveFrame
public import Plaquette.GroveCover
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Finite generating functions of independent pair tags. The sign is immaterial in even moments. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Surface
open Matrix Tensor Mirror Filter Topology
open scoped Kronecker Matrix.Norms.Operator
namespace Grove
set_option synthInstance.maxSize 4096

variable {I J κ C α : Type} [DecidableEq I] [DecidableEq J]
    [Fintype κ] [DecidableEq κ] [Fintype C] [DecidableEq C]

variable [Fintype I] [Fintype J] {τ : Type} [Fintype τ] [DecidableEq τ]

def mon (w : I → ℂ) (s : Fock I) : ℂ := ∏ i ∈ s, w i

def series (H : α → Sq κ) (l : List α) (D : I → Duo κ α) (w : I → ℂ) : ℂ :=
  ∑ s : Fock I, mon (-w) s * (moment H l D s : ℂ)

def source (a : Slice C κ α) (l : List α) (D : I → Duo κ α) (u : I → ℂ) (n : ℕ) :=
  ∑ s : Fock I, mon u s • (fun h => (slab a l D s n h : ℂ))

def FitsAt (p : Bool → I → J) (w : J → ℂ) (u v : I → ℂ) :=
  (∀ i, w (p false i) = u i) ∧ ∀ i, w (p true i) = -star (v i)

variable {p : Bool → I → J} {w : J → ℂ} {u v : I → ℂ}

omit [DecidableEq J] in
theorem FitsAt.collect (h : FitsAt p w u v) (hp : Divides p) (s t : Fock I) :
    mon (-w) ((Grove.collect s t).map (halves hp).toEmbedding) =
      (mon u s * star (mon v t)) * (-1:ℂ)^s.card := by
  rw [mon,prod_map,Grove.collect,prod_union (sides_disjoint _ _),prod_map,prod_map]
  change (∏ i ∈ s, -w (p false i)) * (∏ i ∈ t, -w (p true i)) = _
  simp only [h.1,h.2,neg_neg,prod_neg,mon,star_prod]
  ring

end Grove
end Surface
end Plaquette
