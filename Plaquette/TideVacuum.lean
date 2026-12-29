module

public import Plaquette.TideAssembly
public import Plaquette.PathGrade
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! The tag-free surface vector does not depend on the ambient label type. -/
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


variable {C : Type} [Fintype C] [DecidableEq C]

omit [Fintype I] [Fintype J] in
theorem no_tags (a : Slice C κ α) (o : I → ℕ) (r : J → ℕ)
    (A : I → α → Sq κ) (B : J → α → Sq κ) (l : List α) (x : Paths C l) :
    a.history o A l x ∅ = a.history r B l x ∅ := by
  induction l with
  | nil => simp [Slice.history]
  | cons z l ih =>
    obtain ⟨s,x⟩ := x
    rw [Phase.history_empty,Phase.history_empty,ih]

theorem vacuum (a : Slice C κ α) (l : List α) (D : I → Duo κ α) (k : ℕ) :
    Grove.slab a l D ∅ k = a.vacuum l k := by
  have he : Grove.both (∅ : Fock I) = ∅ := by simp [Grove.both]
  funext x
  rw [Grove.slab,he,Slice.vacuum,Slice.coefficient,Slice.coefficient,
    Slice.vector,Slice.vector,no_tags _ _ Fin.val _ (markScale (four (0:Duo κ α) 0) (dt k))]

end Tide
end Surface
end Plaquette
