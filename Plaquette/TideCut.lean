module

public import Plaquette.TideEmbed
public import Plaquette.CutTable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! Extracting the active history on a subinterval. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Surface
open Matrix Tensor Mirror Filter Topology NormedSpace
open scoped Kronecker Matrix.Norms.Operator
namespace Tide
set_option synthInstance.maxSize 4096

variable {I J κ α γ : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype κ] [DecidableEq κ]

open Grove
variable {H : α → Sq κ} {l : List α} {F : I → Duo κ α}

def select (κ : Type) (e : I ↪ J) (r : Fock J) : Table κ J →ₗ[ℝ] Table κ I where
  toFun X := X ∘ index e r
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

omit [DecidableEq κ] [Fintype κ] [DecidableEq I] [Fintype I] [Fintype J] in
theorem select_at (e : I ↪ J) (r : Fock J) (X : Table κ J) (s : Fock I) :
    select κ e r X s = X (index e r s) := rfl

variable [Nonempty κ] {o : J → ℕ} {e : I ↪ J} {r : Fock J}
    (h : FitsUnder o e r)

include h

theorem FitsUnder.evolve (H : Sq κ) (F : J → Sq κ) (Y : Table κ J)
    (hr : ∀ j ∈ r, F j = 0) :
    select κ e r (integrate (driving H o F) Y) =
      integrate (driving H (o ∘ e) (F ∘ e)) (select κ e r Y) := by
  apply exp_range _ _ _ (LinearMap.continuous_of_finiteDimensional _)
  intro X
  change select κ e r (driving H o F X) = driving H (o ∘ e) (F ∘ e) (select κ e r X)
  funext s
  simp only [select_at,drive]
  congr 1
  let f := fun j => signAt o j (index e r s) • (F j * X ((index e r s).erase j))
  have hx : ∑ j ∈ index e r s, f j = ∑ i ∈ s, f (e i) := by
    rw [index,sum_union (h.disjoint s),sum_eq_zero (s:=r) (fun j hj => by simp [f,hr j hj]),
      add_zero,sum_map]
  refine hx.trans (sum_congr rfl fun i _ => ?_)
  simp only [f,h.erase,h.sign,Function.comp_apply]

theorem FitsUnder.sequence (H : α → Sq κ) (F : J → α → Sq κ) (u v : List α)
    (hr : ∀ z ∈ u, ∀ j ∈ r, F j z = 0)
    (hy : ∀ t, t ≠ ∅ → jets H o F v (index e r t) = 0) :
    select κ e r (jets H o F (u ++ v)) =
      rightEnd (jets H o F v r) (jets H (o ∘ e) (F ∘ e) u) := by
  induction u with
  | nil =>
    rw [List.nil_append,jets]
    funext s
    rw [select_at,rightEnd_apply,origin]
    split
    · next hs => subst s; simp [index]
    · next hs => rw [hy _ hs,zero_mul]
  | cons z u ih =>
    rw [List.cons_append,jets,h.evolve _ _ _ (hr z (by simp)),
      ih (fun w hw => hr w (List.mem_cons_of_mem _ hw)),rightEnd_flow,jets]
    rfl

end Tide
end Surface
end Plaquette
