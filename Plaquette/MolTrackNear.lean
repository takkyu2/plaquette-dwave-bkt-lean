module

public import Plaquette.MolTrackJoint
public import Plaquette.CableFix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Separation on the initial dual graph implies disjoint electronic support. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open scoped Plaquette.Seven
open Plaquette.Cellar

namespace Track
open Plaquette.Track Plaquette.Mol.Cellar Plaquette.Mol.Cellar.Wire Square Beads Harmonic
open Plaquette.Cellar.Wire (RouteMap)
variable {n r m q : ℕ} {a b : Bool} {x y : Site n} {i j : Fin (r+1)}

variable {e f : Bond n} {p t : Leg n r} {u v : Point n r}

variable (hr : 2 ≤ r) {w : Freq (Leg n r)} {z : Current n}

open Matrix Tensor NormedSpace
variable {J O ρ : Type} [DecidableEq J] [Fintype J] [DecidableEq O] [Fintype O]
  [Fintype ρ] [DecidableEq ρ]
  (P : Tuning) (S : Shifts J O) (L : Seating (Point n r) J ρ) (F : Point n r → ℕ → Crown.Tag J)
  {Y : Sq (Fock ρ)}

open Height Coarse Coarse.Background Seed Seed.Coat
variable {A B : Part n}

theorem finish_close (p : Leg n r) : R ((finish p).1 - p.1.1) ≤ 1 := by
  rcases p with ⟨e,i⟩
  cases i using Fin.lastCases with
  | last =>
    simpa [finish_last,Plaquette.Track.joint,tip,R_zero] using (R_step (0:Site n) e.2).1
  | cast i => simp [middle,R_zero]

theorem supported_near (hv : v ∈ (layout n hr).support (Cable.strip (Fin (r+1)) A)) :
    Near (region seats A) 1 v.1 := by
  obtain ⟨p,hp,ht⟩ := mem_biUnion.mp hv
  refine ⟨p.1.1,into_region seats ((Cable.mem_strip p).mp hp) (head_seat _),?_⟩
  change v ∈ ({start p,finish p}:Finset _) at ht
  rcases mem_insert.mp ht with h|h
  · rw [h]; simp [Plaquette.Track.start,R_zero]
  rw [mem_singleton.mp h]
  exact finish_close p

theorem legs_apart (h : Polymer.Apart (near n) A B) :
    Disjoint ((layout n hr).support (Cable.strip (Fin (r+1)) A))
      ((layout n hr).support (Cable.strip (Fin (r+1)) B)) := by
  apply disjoint_left.mpr
  intro v hv hw
  have hi := (apart_region h).separate
    (show 1+1+0 ≤ reach 0 by norm_num [reach,spanR])
    (supported_near hr hv) (supported_near hr hw)
  simp [R_zero] at hi

omit [DecidableEq O] in
theorem activity_inputs : Inputs (Mol.Cellar.Wire.electronic P (layout n hr) S L F) :=
  disjoint_inputs P _ S L F fun _ _ h => legs_apart hr h

theorem misses (h : Far reachFactor (region seats A) (faultsOf x y))
    (hv : v ∈ (layout n hr).support (Cable.strip (Fin (r+1)) A)) :
    v.1 ∉ faultsOf x y := by
  intro hf
  obtain ⟨t,ht,hu⟩ := supported_near hr hv
  have he := h t ht v.1 hf
  rw [reverse_dist] at he
  exact (not_lt_of_ge (hu.trans (by norm_num [reachFactor] : 1 ≤ reachFactor))) he

omit [DecidableEq O] in
theorem activity_agrees {H : Point n r → ℕ → Crown.Tag J}
    (h : ∀ v : Point n r, v.1 ∉ faultsOf x y → H v = F v) :
    Cable.Agrees x y (Mol.Cellar.Wire.electronic P (layout n hr) S L F)
      (Mol.Cellar.Wire.electronic P (layout n hr) S L H) := by
  intro A ha z _
  have he : sourceBlock P L H ((layout n hr).support (Cable.strip (Fin (r+1)) A)) =
      sourceBlock P L F ((layout n hr).support (Cable.strip (Fin (r+1)) A)) :=
    pack_congr fun v hv => by simp only [h v (misses hr ha hv)]
  simp only [Mol.Cellar.Wire.electronic,Beads.roll,Mol.Cellar.Wire.extract,he]

end Track
end Mol
end Plaquette
