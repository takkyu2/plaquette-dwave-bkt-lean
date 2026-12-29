module

public import Plaquette.PathWire
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! One and only one pinned integer height for each admissible current. The bijection also applies to complex or signed sums. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Height
open Tensor

variable {n : ℕ}

open Harmonic

def Member (x y : Site n) (m : Winding) (j : Current n) : Prop :=
  net (realJ j) = source x y ∧ dir j = m

abbrev Sector (x y : Site n) (m : Winding) := {j : Current n // Member x y m j}

theorem sector_mem (x y : Site n) (m : Winding) (j : Current n) :
    Member x y m j ↔ ∃ h : Pinned n, j = wire x y m + cycleJ h := by
  rw [← rotation_kernel,wire_net,wire_dir]
  rfl

def string (x y : Site n) (m : Winding) (h : Pinned n) : Sector x y m :=
  ⟨wire x y m + cycleJ h,(sector_mem x y m _).mpr ⟨h,rfl⟩⟩

theorem sector_bij (x y : Site n) (m : Winding) : Function.Bijective (string x y m) := by
  constructor
  · intro h k e
    have he : wire x y m + cycleJ h = wire x y m + cycleJ k := congrArg Subtype.val e
    exact cycles_distinct (add_left_cancel he)
  intro j
  obtain ⟨h,he⟩ := (sector_mem x y m j.val).mp j.property
  exact ⟨h,Subtype.ext he.symm⟩

def reindex (x y : Site n) (m : Winding) := Equiv.ofBijective _ (sector_bij x y m)

theorem sector_tsum {A : Type} [AddCommMonoid A] [TopologicalSpace A]
    (x y : Site n) (m : Winding) (F : Current n → A) :
    (∑' j : Sector x y m, F j.val) = ∑' k : Pinned n, F (wire x y m + cycleJ k) :=
  ((reindex x y m).tsum_eq (fun j => F j.val)).symm

def field (x y : Site n) (m : Winding) := free (realJ (wire x y m))
def offset (x y : Site n) (m : Winding) := lift (realJ (wire x y m))

theorem field_cost (x y : Site n) (m : Winding) :
    cost (field x y m) = resistance x y + ∑ a, drift x y m a ^ 2 := by
  rw [field,free_cost,wire_net,wire_flux]
  rfl

theorem field_eq (x y : Site n) (m : Winding) :
    field x y m = slope (voltage x y) + constant n (drift x y m) := by
  rw [field,free_eq,wire_flux,driver,wire_net]
  rfl

theorem all_heights (x y : Site n) (m : Winding) (k : Pinned n) :
    realJ (wire x y m + cycleJ k) =
      field x y m + rot (offset x y m + castH k) := by
  rw [realJ_add,cycle_act,field,free,offset]
  have hr (f g : Face n) : rot (f+g) = rot f + rot g := by
    funext a; cases a <;> simp [rot,mulVec_add,add_comm]
  rw [hr,← add_assoc,sub_add_cancel]

end Height
end Plaquette
