module

public import Plaquette.GasClique
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Replace every connected subset by one object. Two such objects are compatible exactly when all cross pairs avoid contact. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Polymer
open scoped Classical

variable {α : Type} {G : Contact α} {A B D E U V : Finset α} {x y : α}
variable [DecidableEq α] {R : Type} [CommSemiring R] {f g : Finset α → R} {u v : α → R}


def groups (G : Contact α) : Contact (Finset α) where
  hit A B := A=B ∨ ¬Apart G A B
  self _ := Or.inl rfl
  symm := fun h => h.elim (fun e => Or.inl e.symm) fun hn => Or.inr (fun a => hn a.symm)

def zones (G : Contact α) (D : Finset α) := D.powerset.filter (Linked G)
omit [DecidableEq α] in
@[simp] theorem mem_zones : A ∈ zones G D ↔ A ⊆ D ∧ Linked G A := by simp [zones]

theorem pinned_clique (G : Contact α) (D : Finset α) (x : α) :
    Clique (groups G) (pinned G D x) :=
  fun _ ha _ hb => Or.inr fun h =>
    h x (mem_pinned.mp ha).2.1 x (mem_pinned.mp hb).2.1 (G.self x)

theorem rest_zones (G : Contact α) (D : Finset α) (x : α) :
    zones G D \ pinned G D x = zones G (D.erase x) := by
  ext A
  rw [mem_sdiff,mem_pinned,mem_zones,mem_zones]
  have he : A ⊆ D.erase x ↔ A ⊆ D ∧ x ∉ A :=
    ⟨fun h => ⟨h.trans (erase_subset _ _),fun hx => notMem_erase x D (h hx)⟩,
      fun ⟨h,hx⟩ y hy => mem_erase.mpr ⟨fun e => hx (e ▸ hy),h hy⟩⟩
  rw [he]
  tauto

theorem outside_zones (G : Contact α) (D A : Finset α) :
    zones G D \ hood (groups G) (zones G D) A = zones G (exterior G D A) := by
  ext B
  rw [mem_sdiff,mem_hood,mem_zones,mem_zones]
  constructor
  · rintro ⟨⟨hb,hl⟩,hn⟩
    exact ⟨(apart_subset hb).mp (Classical.byContradiction fun h => hn ⟨⟨hb,hl⟩,Or.inr h⟩),hl⟩
  rintro ⟨hs,hl⟩
  have hb : B ⊆ D := hs.trans (filter_subset ..)
  have he := (apart_subset hb).mpr hs
  refine ⟨⟨hb,hl⟩,fun h => ?_⟩
  rcases h.2 with rfl|hn
  · obtain ⟨y,hy⟩ := hl.1
    exact he y hy y hy (G.self y)
  exact hn he

theorem Factor.collect (h : Factor G D f) : total f D = gas (groups G) f (zones G D) := by
  induction D using Finset.strongInductionOn with
  | _ D ih =>
    rcases D.eq_empty_or_nonempty with he|⟨x,hx⟩
    · rw [he,total_empty,h.unit]
      have hv : zones G ∅ = ∅ := by ext A; by_cases hh : A = ∅ <;> simp [hh,Linked]
      rw [hv,gas_empty]
    have hp : pinned G D x ⊆ zones G D := fun _ ha =>
      mem_zones.mpr ⟨(mem_pinned.mp ha).1,(mem_pinned.mp ha).2.2⟩
    rw [h.pin x,gas_clique hp (pinned_clique G D x),rest_zones,
      ih _ (erase_ssubset hx) (h.restrict (erase_subset ..))]
    refine congrArg (·+_) (sum_congr rfl fun A ha => ?_)
    obtain ⟨hs,hy,_⟩ := mem_pinned.mp ha
    have hl := exterior_lt (G:=G) hs ⟨x,hy⟩
    rw [outside_zones,ih _ hl (h.restrict hl.1)]

end Polymer
end Plaquette
