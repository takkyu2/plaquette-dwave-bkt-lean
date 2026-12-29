module

public import Plaquette.MolChairFactor
public import Plaquette.MolChairCargo
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Independent real one-cell words commute across cells and peel off a complex marked block. -/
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

variable (L : Seating V J ρ)

def plant (v : V) := (tint _).comp (embedCell L v)

omit [DecidableEq V] in
theorem plant_eq (v : V) (Y : Sq (Room J)) :
    plant L v Y = tint _ (embedCell L v Y) := rfl

omit [DecidableEq V] in
theorem plant_exp (v : V) (Y : Sq (Room J)) : plant L v (exp Y) = exp (plant L v Y) := by
  rw [plant_eq,plant_eq,embedCell,Lift.entry_exp,tint_exp]

variable {L} {X : V → Sq (Room J)} {Y : CM (Fock ρ)}

def Within (L : Seating V J ρ) (A : Finset V) (X : V → Sq (Room J)) :=
  ∀ v ∈ A, Here (plate L) {v} (plant L v (X v))

omit [DecidableEq V]
theorem Within.separate (hx : Within L A X) : Separate A fun v => plant L v (X v) :=
  fun v hv u hu hne => (hx v hv).pass (hx u hu).away (by simp [hne])

theorem Within.here (hx : Within L A X) :
    Here (plate L) A (pack A fun v => plant L v (X v)) :=
  Here.pack_all _ fun v hv => (hx v hv).more (singleton_subset_iff.mpr hv)

theorem Within.peel (hx : Within L A X) (hy : Away (plate L) T Y) (hd : Disjoint A T) :
    (pack A (fun v => plant L v (X v)) * Y).trace =
      (∏ v ∈ A, ((X v).trace:ℂ) / Fintype.card (Room J)) * Y.trace := by
  have ht := traced_pack (D:=A) (E:=dropIn L) (X:=fun v => tint _ (X v))
    (Z:=Y) (fun v hv u hu hne F => by
      rw [dropIn_eq]
      exact dropIn_pass L ((hx u hu).away _ (mt mem_singleton.mp hne)) F)
    (fun v hv F => (dropIn_pass L (hy v (disjoint_left.mp hd hv)) F).symm)
  simp only [dropIn_eq,tint_trace] at ht
  exact ht

theorem embed_actual (L : Seating V J ρ) (v : V) (l : Levels) (U d γ g : ℝ) :
    embedCell L v (Intra.trueH (chair J) l U d γ g) = Intra.trueH (plate L v) l U d γ g := by
  simp only [Intra.trueH,core,Intra.T,Intra.V,Intra.port,Intra.extra,tax,hop2,beam,shaft,
    map_add,map_smul,map_sum,map_one,map_mul,map_sub,insert_plate,field,between,(seated L).side,(chair_ok J).side]

end Cellar.Wire
end Mol
end Plaquette
