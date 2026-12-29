module

public import Plaquette.GroveElement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! Moving a single odd mark between complementary histories. -/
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


def twist (o : I → ℕ) (s : Fock I) := ∏ i ∈ s, signAt o i univ

theorem flip_insert (o : I → ℕ) (s : Fock I) (i : I) (hi : i ∉ s) :
    twist o (insert i s) * signAt o i (insert i s) = twist o s * signAt o i sᶜ := by
  have he : signAt o i univ = signAt o i s * signAt o i sᶜ := by
    simp only [Wedge.sign_eq,prod_mul_prod_compl]
  rw [twist,prod_insert hi,he,sign_insert _ _ hi,ite_eq_right (lt_irrefl _),one_mul,twist]
  linear_combination (signAt o i sᶜ * ∏ j ∈ s, signAt o j univ) * sign_square o i s

theorem compl_insert (s : Fock I) (i : I) : (insert i s)ᶜ = (sᶜ).erase i := by
  ext j; simp

theorem transfer {G : Type} [AddCommMonoid G] (X Y : Fock I → I → G)
    (he : ∀ s i, i ∉ s → X (insert i s) i = Y s i) :
    (∑ s, ∑ i ∈ s, X s i) = ∑ s, ∑ i ∈ sᶜ, Y s i := by
  have hu (s : Fock I) (f : I → G) : ∑ i ∈ s, f i = ∑ i, if i ∈ s then f i else 0 := by
    rw [← sum_filter]; simp
  rw [sum_congr rfl (fun s _ => hu s (X s)),sum_congr rfl (fun s _ => hu sᶜ (Y s))]
  simp only [mem_compl]
  rw [sum_comm,sum_comm (f:=fun s i => if i ∉ s then Y s i else 0)]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_filter,← sum_filter]
  symm
  refine sum_bij' (fun s _ => insert i s) (fun t _ => t.erase i)
    (by simp) (by simp) ?_ ?_ ?_
  · intro s hs; exact erase_insert (mem_filter.mp hs).2
  · intro t ht; exact insert_erase (mem_filter.mp ht).2
  · intro s hs; exact (he _ _ (mem_filter.mp hs).2).symm

end Tide
end Surface
end Plaquette
