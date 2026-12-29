module

public import Plaquette.NewSolo
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Split off a choice available only to isolated inputs. Sum its compatible configurations after conditioning on all other choices. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Polymer
open scoped Classical

variable {α : Type} {G : Contact α} {A B D E U V : Finset α} {x y : α}
variable [DecidableEq α] {R : Type} [CommSemiring R] {f g : Finset α → R} {u v : α → R}


def disjointTerm (G : Contact α) (v : α → R) (g : Finset α → R) (U V : Finset α) :=
  if Apart G U V then term G v U * g V else 0

theorem solo_sum (G : Contact α) (g : Finset α → R) (v : α → R) (A : Finset α) :
    fuse (disjointTerm G v g) A =
      ∑ U ∈ (solo G A).powerset, (∏ x ∈ U, v x)*g (A \ U) := by
  have he : (solo G A).powerset = A.powerset.filter (fun U => U ⊆ solo G A) := by
    ext U
    simp only [mem_powerset,mem_filter]
    exact (and_iff_right_of_imp fun h => h.trans (solo_sub ..)).symm
  rw [he,sum_filter,fuse]
  refine sum_congr rfl fun U hu => ?_
  have hs := mem_powerset.mp hu
  rw [sum_eq_single (A \ U)]
  · rw [ite_eq_left (union_sdiff_of_subset hs),disjointTerm,term]
    simp only [solo_iff hs]
    by_cases ha : Fits G U <;> by_cases hp : Apart G U (A \ U) <;> simp [ha,hp]
  · intro V _ hn
    by_cases ha : U∪V=A
    · rw [ite_eq_left ha,disjointTerm,ite_eq_right]
      intro hp
      exact hn (by rw [← ha,union_sdiff_cancel_left hp.disjoint])
    rw [ite_eq_right ha]
  · exact fun h => False.elim (h (mem_powerset.mpr sdiff_subset))

theorem solo_total (G : Contact α) (D : Finset α) (g : Finset α → R) (v : α → R) :
    total (fuse (disjointTerm G v g)) D =
      ∑ A ∈ D.powerset, gas G v (exterior G D A) * g A := by
  rw [total,fuse_total,sum_comm]
  refine sum_congr rfl fun A _ => ?_
  have he : (exterior G D A).powerset =
      D.powerset.filter (fun U => Apart G U A) := by
    ext U
    rw [mem_filter,mem_powerset,mem_powerset]
    exact ⟨fun h => ⟨h.trans (filter_subset ..),
      ((apart_subset (h.trans (filter_subset ..))).mpr h).symm⟩,
      fun h => (apart_subset h.1).mp h.2.symm⟩
  rw [gas,he,sum_mul,sum_filter]
  rfl

theorem renew_total (G : Contact α) (D : Finset α) (f : Finset α → R) (u v : α → R) :
    total (renew G f (u+v)) D =
      ∑ A ∈ D.powerset, gas G v (exterior G D A) * renew G f u A := by
  rw [← solo_total]
  exact sum_congr rfl fun _ _ => (renew_add ..).trans (solo_sum ..).symm

end Polymer
end Plaquette
