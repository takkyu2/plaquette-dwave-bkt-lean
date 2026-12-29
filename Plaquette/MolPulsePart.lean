module

public import Plaquette.MolPulseOff
public import Plaquette.MolPulseContract
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Splitting marked cells from free cells and padding the missing edges. -/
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

variable {L : Seating V J ρ} {X W : V → Sq (Room J)} {Y Z : CM (Fock ρ)}

variable [Fintype O] {G : RouteMap V E} {S : Shifts J O} {P : Tuning} {δ σ : ℝ}
  {f₀ : ℕ → Tag J} {F : V → ℕ → Tag J} {s : V → Seen (Tag J)}
  {C : Batch E (Fock ρ)} {t θ : ℝ} {Q : Sq (Fock ρ × Bool)}

variable {B K W₀ : Finset E}
variable (P : Tuning) (G : RouteMap V E) (S : Shifts J O) (L : Seating V J ρ)

def field (w : V → ℂ) (z : E → ℂ) (A : Finset V) (D : Finset E) :=
  background G S (seated L) P.l P.U P.d P.γ P.lam P.g P.β w z A D

def atNode (w : V → ℂ) (v : V) :=
  partV (seated L) P.l P.U P.d P.γ P.g P.β w v

def neutral (x : ℝ) (z : E → ℂ) (K : Finset E) (κ : Type) [DecidableEq κ] :=
  ∑ e ∈ K, blank x (z e) • (1:CM κ)

def indoor (G : RouteMap V E) (T : Finset V) (D : Finset E) :=
  D.filter fun e => G.ends e ⊆ T

omit [DecidableEq E] [DecidableEq O] in
theorem field_sum (w : V → ℂ) (z : E → ℂ) (A : Finset V) (D : Finset E) :
    field P G S L w z A D = (∑ v ∈ A, atNode P L w v) + ∑ e ∈ D, pieceAt P G S L z w e :=
  background_sum ..

omit [DecidableEq E] in
theorem indoor_in (T : Finset V) (D : Finset E) :
    G.Contains T (indoor G T D) := fun _ he => (mem_filter.mp he).2

omit [DecidableEq E] in
theorem zero_product (hne : ¬ G.ends e ⊆ T) : enabled T (G.src e) * enabled T (G.dst e) = 0 := by
  by_cases h : G.src e ∈ T
  · have h' : G.dst e ∉ T := fun hh => hne (insert_subset h (singleton_subset_iff.mpr hh))
    simp [enabled,h']
  simp [enabled,h]

theorem atNode_zero [Nonempty J] (hv : v ∉ T) :
    atNode P L (enabled T) v = plant L v (P.freeCell J) := by
  rw [atNode,partV,enabled,ite_eq_right hv,local_zero,Tuning.freeCell,plant_eq,embed_idle]
  rfl

theorem nodes_split [Nonempty J] (ht : T ⊆ A) :
    (∑ v ∈ A, atNode P L (enabled T) v) = (∑ v ∈ A \ T, plant L v (P.freeCell J)) +
      (∑ v ∈ T, atNode P L (enabled T) v) := by
  rw [← sum_sdiff ht]
  congr 1
  exact sum_congr rfl fun v hv => atNode_zero P L (mem_sdiff.mp hv).2

open scoped Matrix.Norms.Operator in
omit [DecidableEq O] in
theorem pulse_eval [Fintype E] (z : E → ℂ) (D K W : Finset E) :
    pulses K (billRate P J S z) (actPair P G S L D) W =
      ∑ e ∈ K, burst P G S L z e (flipAt D e W) := by
  simp only [pulses,Finset.sum_apply,Pi.smul_apply,actPair,burst]

end Cellar.Wire
end Mol
end Plaquette
