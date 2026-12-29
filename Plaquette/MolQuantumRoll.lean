module

public import Plaquette.MolQuantumWidth
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Roll the physical current coefficients onto the unsplit edges. -/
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

open Harmonic Seed.Coat
variable {n : ℕ} {ε X₀ : ℝ} {p : ℕ}
variable (P : Tuning) (G : RouteMap V (Bond n × ι)) (S : Shifts J O)
  (L : Seating V J ρ) (F : V → ℕ → Tag J)

def electronic : Errors n := roll (extract P G S L F)

omit [DecidableEq O] in
theorem disjoint_inputs
    (hd : ∀ A B, Polymer.Apart (near n) A B →
      Disjoint (G.support (Cable.strip ι A)) (G.support (Cable.strip ι B))) :
    Inputs (electronic P G S L F) := by
  constructor
  · simp only [electronic,roll,Cable.strip,empty_product]
    exact extract_empty P G S L F
  intro A B hab u v hu hv
  have he : Disjoint (Cable.strip ι A) (Cable.strip ι B) :=
    disjoint_left.mpr fun _ hi hj => disjoint_left.mp hab.disjoint
      ((Cable.mem_strip _).mp hi) ((Cable.mem_strip _).mp hj)
  have ht : Cable.strip ι (A ∪ B) = Cable.strip ι A ∪ Cable.strip ι B := by ext; simp
  rw [electronic,roll,ht]
  exact extract_split P G S L F (hd A B hab) he (i:=spread ι u) (j:=spread ι v)
    (fun _ hx => hu _ (mt (Cable.mem_strip _).mpr hx))
    (fun _ hx => hv _ (mt (Cable.mem_strip _).mpr hx))

variable {P F} [Nonempty J] [Fintype V]
omit [DecidableEq O] in
theorem Prepared.control (hs : Prepared J O ε P.cap P.p δ R)
    (hp : Regular P J O δ R σ) (hf : ∀ v, Fresh (F v) P.p)
    (hx : P.linkX O = Fintype.card ι * (2*a^2)) (hu : P.linkX O ≤ P.cap) :
    Cable.control a ε ι (electronic P G S L F) := by
  apply roll_control (H:=packed P G S L F) G.sparse (hs.cut _ hp.linkX_nn hu)
    (extract_local P G S L F)
  intro A z hz
  rw [← hx,← hs.exactCost]
  exact hp.turned G S L hf A hz
end Cellar.Wire
end Mol
end Plaquette
