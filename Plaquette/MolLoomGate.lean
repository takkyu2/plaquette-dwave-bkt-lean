module

public import Plaquette.RegionHeat
public import Plaquette.MolWireInsert
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Vertex products in the electron algebra and their Euclidean realification. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open scoped Plaquette.Seven
open Plaquette.Cellar
open Plaquette.Cellar.Wire

namespace Cellar
open Matrix NormedSpace Tensor Plaquette.Lattice Crown Filter Topology
open scoped Matrix.Norms.L2Operator
variable {ι κ α : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

variable {J : Type} [Fintype J] [DecidableEq J]
open scoped Kronecker

variable {l : Levels} {d U : ℝ}

variable {M : Tag J → Rep κ} {i j : Tag J} {A B : Op Orb} {X Y : Sq κ}

open Beads
variable {r t q γ w a b c u v s δ ε : ℝ} {p n : ℕ} {f : ℕ → Tag J}
  {D : Finset (Tag J)} {Y₁ Y₂ : Double J} {z : Seen (Tag J)}
  {E : Corner (Deck J) κ} {H : Sq κ}

variable {β g : ℝ}

namespace Wire
variable {D F : Rep κ} {z w' : ℂ} {C Z : CM κ}

open Plaquette.Mol.Cellar.Duo
variable {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
  {s t : Finset V} {v u : V} {M : V → Tag J → Rep κ}

open Beads.Region
variable {A : Finset V} {x y : E → Slot V J} {i j : E}
  {m : ℕ} {K L : ℝ}

def realCopy (κ : Type) [Fintype κ] [DecidableEq κ] := (double κ).comp (tint κ)

theorem realCopy_tr (X : Sq κ) : realCopy κ Xᵀ = (realCopy κ X)ᵀ := by
  simp only [realCopy,AlgHom.comp_apply,double_adjoint,tint_adjoint]

theorem realCopy_proj (hx : Projection X) : Projection (realCopy κ X) :=
  ⟨by rw [IsSymm,← realCopy_tr,hx.symm.eq],by rw [← map_mul,hx.idem]⟩

theorem tint_inj (κ : Type) [Fintype κ] [DecidableEq κ] : Function.Injective (tint κ) := by
  intro A B h
  ext i j
  exact Complex.ofReal_inj.mp (congrFun (congrFun h i) j)

theorem tint_comm (h : Commute (tint κ X) (tint κ Y)) : Commute X Y :=
  (tint_inj κ) (by rw [map_mul,map_mul,h.eq])

variable (h : Family M)
def gate (h : Family M) (l : Levels) (v : V) := (board (h.back v) l).full.P
def gates (h : Family M) (l : Levels) (s : Finset V) := pack s (gate h l)

section
omit [DecidableEq V]
theorem gate_here (l : Levels) (hv : v ∈ s) : Here M s (tint κ (gate h l v)) :=
  full_here h hv l 1

theorem gates_sep (l : Levels) (s : Finset V) : Separate s (gate h l) := by
  intro v hv u hu hne
  exact tint_comm ((gate_here h l (mem_singleton_self v)).pass
    (gate_here h l (mem_singleton_self u)).away (by simp [hne]))

theorem gate_proj (l : Levels) (v : V) : Projection (gate h l v) := (board (h.back v) l).full.proj

theorem gates_proj (l : Levels) (s : Finset V) : Projection (gates h l s) :=
  pack_projected (gates_sep h l s) fun v _ => gate_proj h l v


end

theorem gate_at_set (l : Levels) (hv : v ∈ s) : gate h l v * gates h l s = gates h l s := by
  rw [gates,(gates_sep h l s).left hv,← Matrix.mul_assoc,(gate_proj h l v).idem]

theorem unite (l : Levels) {a : Slot V J} (hv : a.1 ∈ s) :
    oneP (single M a) l * gates h l s = gates h l s := by
  conv => lhs; rhs; rw [← gate_at_set h l hv]
  rw [← Matrix.mul_assoc,oneP,single,gate,full_gate]
  exact gate_at_set h l hv

theorem unite' (l : Levels) {a : Slot V J} (hv : a.1 ∈ s) :
    gates h l s * oneP (single M a) l = gates h l s := by
  have ht := congrArg Matrix.transpose (unite h l hv)
  rwa [transpose_mul,(gates_proj h l s).symm.eq,
    ((single M a).proj (low_proj l)).symm.eq] at ht

end Wire

end Cellar
end Mol
end Plaquette
