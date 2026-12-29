module

public import Plaquette.BinCount
public import Plaquette.Bookends
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp

/-! Factor an entire run of active time bins from a four-label history. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Surface
open Matrix Tensor Mirror
open scoped Kronecker Matrix.Norms.Operator
open Plaquette.Lattice Plaquette.Lattice.Time Mol.Optic
open NormedSpace Filter Topology
set_option synthInstance.maxSize 4096
variable {κ : Type} [Fintype κ] [DecidableEq κ]

variable {α ι : Type} [DecidableEq ι] [Fintype ι] [Nonempty κ]
variable {o : ι → ℕ} {e : Bool ↪ ι} {r : Fock ι} (h : Fits o e r)
variable (H : α → Sq κ) (F : ι → α → Sq κ) (G : Bool → α → Sq κ)

theorem jets_right (o : ι → ℕ) (v y : List α) (B : Sq κ)
    (hy : jets H o F y = rightEnd B (origin κ ι)) :
    jets H o F (v ++ y) = rightEnd B (jets H o F v) := by
  induction v with
  | nil => rw [List.nil_append,hy,jets]
  | cons u v ih => rw [List.cons_append,jets,ih,rightEnd_flow,jets]

include h in
theorem Fits.series (u v : List α)
    (he : ∀ z ∈ u, ∀ i, F (e i) z = G i z)
    (hr : ∀ z ∈ u, ∀ j ∈ r, F j z = 0)
    (hy : ∀ t, t ≠ ∅ → jets H o F v (prefixTags e r t) = 0) :
    cutout κ (prefixTags e r) (jets H o F (u ++ v)) =
      rightEnd (jets H o F v r) (jets H Bool.toNat G u) := by
  induction u with
  | nil =>
    rw [List.nil_append,jets]
    funext s
    rw [cutout_apply,rightEnd_apply,origin]
    split
    · next hs => subst s; simp [prefixTags]
    · next hs => rw [hy _ hs,zero_mul]
  | cons z u ih =>
    rw [List.cons_append,jets,h.evolve _ _ (fun i => G i z) _ (he z (by simp)) (hr z (by simp)),
      ih (fun w hw => he w (List.mem_cons_of_mem _ hw)) (fun w hw => hr w
        (List.mem_cons_of_mem _ hw)),rightEnd_flow,jets]

include h in
theorem Fits.series_read (u v : List α)
    (he : ∀ z ∈ u, ∀ i, F (e i) z = G i z)
    (hr : ∀ z ∈ u, ∀ j ∈ r, F j z = 0)
    (hy : ∀ t, t ≠ ∅ → jets H o F v (prefixTags e r t) = 0) :
    jets H o F (u ++ v) (prefixTags e r univ) =
      jets H Bool.toNat G u univ * jets H o F v r :=
  congrFun (h.series H F G u v he hr hy) univ

end Surface
end Plaquette
