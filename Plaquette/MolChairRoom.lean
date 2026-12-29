module

public import Plaquette.ChairBicom
public import Plaquette.MolInstall
public import Plaquette.MolRackSum
public import Plaquette.ChairPass
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Standalone cell, placement in a global electronic Fock space, and scalar dimension. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open scoped Plaquette.Seven
open Plaquette.Cellar
open Plaquette.Cellar.Wire

namespace Cellar.Wire
open Matrix NormedSpace Tensor Plaquette.Lattice Crown Filter Topology Plaquette.Mol.Cellar.Duo Beads
open scoped Matrix.Norms.L2Operator
variable {V E O J κ : Type} [DecidableEq V] [DecidableEq E] [DecidableEq O] [DecidableEq J]
  [Fintype J] [Fintype κ] [DecidableEq κ]
  {l : Levels} {d U γ β g r a b lam R : ℝ} {M : V → Tag J → Rep κ} {h : Family M}
  {A T : Finset V} {D I : Finset E} {v u : V} {e f : E} {z : E → ℂ} {w : V → ℂ}

variable {ι ρ : Type} [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ]
open Matrix

abbrev Room (J : Type) := Fock (Tag J × Orb)
abbrev Seating (V J ρ : Type) := (V × Tag J × Orb) ↪ ρ

def blockAt {α β : Type} (v : α) : β ↪ α × β :=
  ⟨fun b => (v,b), fun _ _ he => congrArg Prod.snd he⟩

def chair (J : Type) [Fintype J] [DecidableEq J] (i : Tag J) : Rep (Room J) :=
  install (blockAt i) i.1

omit [DecidableEq J] in
theorem room_size (J : Type) [Fintype J] : Size J (Room J) := by
  simp only [Size,Room,Fock,Fintype.card_finset,Fintype.card_prod,← pow_mul,mul_comm]

theorem chair_ok (J : Type) [Fintype J] [DecidableEq J] : Back (chair J) :=
  ⟨fun _ _ he => install_apart _ _ fun _ _ h => he (congrArg Prod.fst h),fun _ => rfl⟩

variable (L : Seating V J ρ)

def seat (v : V) := (blockAt v).trans L
def embedCell (v : V) := Lift.entry (seat L v)
def plate (v : V) (i : Tag J) := install ((blockAt i).trans (seat L v)) i.1

omit [DecidableEq V] [Fintype J] [DecidableEq J] in
theorem seated : Family (plate L) := by
  refine ⟨?_,fun _ _ => rfl⟩
  rintro ⟨v,i⟩ ⟨u,j⟩ he
  apply install_apart
  intro x y hn
  have hh : (v,i,x) = (u,j,y) := L.injective hn
  simp only [Prod.mk.injEq] at hh
  exact he (Prod.ext hh.1 hh.2.1)

omit [DecidableEq V] in
theorem insert_plate (v : V) (i : Tag J) (A : Op Orb) :
    embedCell L v ((chair J i).atSite A) = (plate L v i).atSite A :=
  DFunLike.congr_fun (installation (seat L v) (blockAt i) i.1) A

def dropIn (v : V) := Lift.cm (embedCell L v)

omit [DecidableEq V] in
theorem dropIn_eq (v : V) (Y : Sq (Room J)) :
    dropIn L v (tint _ Y) = tint _ (embedCell L v Y) := Lift.cm_tint ..

end Cellar.Wire
end Mol
end Plaquette
