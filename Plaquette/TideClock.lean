module

public import Plaquette.TideAdjoint
public import Plaquette.TideFlux
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! Reverse-order transpose, including the sign from reversing all odd insertions. -/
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


theorem flux_start (o : I → ℕ) (X : Table κ I) :
    flux κ o (origin κ I) X = X univ := by
  rw [flux_eq,sum_eq_single ∅]
  · simp [twist,origin]
  · intro s _ he
    simp [origin,he]
  · simp

theorem flux_end (o : I → ℕ) (X : Table κ I) :
    flux κ o X (origin κ I) = twist o univ • (X univ)ᵀ := by
  rw [flux_eq,sum_eq_single univ]
  · simp [origin]
  · intro s _ he
    have hh : sᶜ ≠ ∅ := by simpa using he
    simp [origin,hh]
  · simp

variable [Nonempty κ]

theorem fold_back (o : I → ℕ) (H : α → Sq κ) (F : I → α → Sq κ) (l v : List α) :
    flux κ o (jets H o F l)
        (jets (fun z => (H z)ᵀ) o (fun i z => (F i z)ᵀ) v) =
      jets (fun z => (H z)ᵀ) o (fun i z => (F i z)ᵀ) (l.reverse ++ v) univ := by
  induction l generalizing v with
  | nil => rw [jets,flux_start,List.reverse_nil,List.nil_append]
  | cons u l ih =>
    rw [jets,exp_pass _ _ _ (flux_drive o (H u) (fun i => F i u)),
      List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ih (u::v)

theorem jets_tr (o : I → ℕ) (H : α → Sq κ) (F : I → α → Sq κ) (l : List α) :
    twist o univ • (jets H o F l univ)ᵀ =
      jets (fun z => (H z)ᵀ) o (fun i z => (F i z)ᵀ) l.reverse univ := by
  simpa only [List.append_nil,jets,flux_end] using fold_back o H F l []

end Tide
end Surface
end Plaquette
