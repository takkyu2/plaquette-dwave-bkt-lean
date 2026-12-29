module

public import Plaquette.Exclusion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Exact deletion identities on finite sets, including simultaneous deletion of the closed neighborhood of an occupied element. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Polymer
open scoped Classical

variable {α : Type} {G : Contact α} {A B D E U V : Finset α} {x y : α}

variable {R : Type} [CommSemiring R] {w : α → R}

def term (G : Contact α) (w : α → R) (A : Finset α) :=
  if Fits G A then ∏ x ∈ A, w x else 0

def gas (G : Contact α) (w : α → R) (A : Finset α) :=
  ∑ U ∈ A.powerset, term G w U

@[simp] theorem term_empty (G : Contact α) (w : α → R) :
    term G w ∅ = 1 := by simp [term,Fits]

@[simp] theorem gas_empty (G : Contact α) (w : α → R) :
    gas G w ∅ = 1 := by simp [gas]

variable [DecidableEq α]

theorem Apart.term (h : Apart G A B) (w : α → R) :
    Polymer.term G w (A∪B) = Polymer.term G w A * Polymer.term G w B := by
  unfold Polymer.term
  rw [h.fits,prod_union h.disjoint]
  by_cases ha : Fits G A <;> by_cases hb : Fits G B <;> simp [ha,hb]

theorem term_insert (hx : x ∉ A) (G : Contact α) (w : α → R) :
    term G w (insert x A) = if ∀ y ∈ A, ¬G.hit x y then w x * term G w A else 0 := by
  unfold term
  rw [fits_insert hx,prod_insert hx]
  split_ifs <;> first | rfl | exact (mul_zero _).symm | exfalso; tauto

theorem gas_insert (hA : A ⊆ D) (hx : x ∉ A) (G : Contact α) (w : α → R) :
    gas G w (insert x A) = gas G w A + w x * gas G w (A \ hood G D x) := by
  have he : (A \ hood G D x).powerset =
      A.powerset.filter (fun U => ∀ y ∈ U, ¬G.hit x y) := by
    ext U
    rw [mem_filter,mem_powerset,mem_powerset]
    exact ⟨fun hu => ⟨hu.trans sdiff_subset,fun y hy e =>
      (mem_sdiff.mp (hu hy)).2 (mem_hood.mpr ⟨hA (mem_sdiff.mp (hu hy)).1,e⟩)⟩,
      fun ⟨hu,hv⟩ y hy => mem_sdiff.mpr ⟨hu hy,fun h => hv y hy (mem_hood.mp h).2⟩⟩
  rw [gas,sum_powerset_insert hx,gas,gas,he,mul_sum,sum_filter]
  exact congrArg (_+·) (sum_congr rfl fun U hu => term_insert
    (fun h => hx ((mem_powerset.mp hu) h)) G w)

theorem gas_delete (hA : A ⊆ D) (hx : x ∈ B) (G : Contact α) (w : α → R) :
    gas G w (A \ B.erase x) = gas G w (A \ B) +
      if x ∈ A then w x * gas G w (A \ (B ∪ hood G D x)) else 0 := by
  by_cases ha : x ∈ A
  · have he : A \ B.erase x = insert x (A \ B) := by
      ext y; by_cases hy : y = x <;> simp [hy,ha]
    rw [he,gas_insert ((sdiff_subset (s:=A) (t:=B)).trans hA)
      (by simp [hx]) G w,ite_eq_left ha]
    congr 3
    ext y; simp; tauto
  rw [ite_eq_right ha,add_zero]
  congr 1
  ext y; by_cases hy : y = x <;> simp [hy,ha]

end Polymer
end Plaquette
