module

public import Plaquette.LawMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Group two finite subsets by their union. Overlaps are retained, even a repeated singleton. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Polymer
open scoped Classical

variable {α : Type} {G : Contact α} {A B D E U V : Finset α} {x y : α}

variable [DecidableEq α] {R : Type} [AddCommMonoid R]

def fuse (F : Finset α → Finset α → R) (A : Finset α) :=
  ∑ U ∈ A.powerset, ∑ V ∈ A.powerset, if U∪V=A then F U V else 0

theorem fuse_eq (F : Finset α → Finset α → R) (ha : A ⊆ D) :
    fuse F A = ∑ p ∈ D.powerset ×ˢ D.powerset with p.1∪p.2=A, F p.1 p.2 := by
  have he : ((D.powerset ×ˢ D.powerset).filter fun p => p.1∪p.2=A) =
      ((A.powerset ×ˢ A.powerset).filter fun p => p.1∪p.2=A) := by
    ext p
    simp only [mem_filter,mem_product,mem_powerset]
    exact ⟨fun h => ⟨⟨h.2 ▸ subset_union_left,h.2 ▸ subset_union_right⟩,h.2⟩,
      fun h => ⟨⟨h.1.1.trans ha,h.1.2.trans ha⟩,h.2⟩⟩
  rw [he,sum_filter,sum_product]
  rfl

theorem fuse_total (F : Finset α → Finset α → R) (A : Finset α) :
    ∑ U ∈ A.powerset, fuse F U = ∑ U ∈ A.powerset, ∑ V ∈ A.powerset, F U V := by
  have hm : ∀ p ∈ A.powerset ×ˢ A.powerset, p.1∪p.2 ∈ A.powerset :=
    fun _ hp => mem_powerset.mpr (union_subset (mem_powerset.mp (mem_product.mp hp).1)
      (mem_powerset.mp (mem_product.mp hp).2))
  refine (sum_congr rfl (fun _ h => fuse_eq F (mem_powerset.mp h))).trans ?_
  have he := sum_fiberwise_of_maps_to (g:=fun p : Finset α × Finset α => p.1∪p.2)
    hm (f:=fun p => F p.1 p.2)
  rw [sum_product] at he
  exact he

theorem fuse_nonneg {f : Finset α → Finset α → ℝ}
    (h : ∀ U ⊆ A, ∀ V ⊆ A, 0 ≤ f U V) : 0 ≤ fuse f A :=
  sum_nonneg fun _ hu => sum_nonneg fun _ hv =>
    ite_nonneg (h _ (mem_powerset.mp hu) _ (mem_powerset.mp hv)) le_rfl

@[simp] theorem fuse_empty (F : Finset α → Finset α → R) : fuse F ∅ = F ∅ ∅ := by
  simp [fuse]

end Polymer
end Plaquette
