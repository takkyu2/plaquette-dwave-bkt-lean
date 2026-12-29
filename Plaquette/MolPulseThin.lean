module

public import Plaquette.MolPulseSplit
public import Plaquette.MolPulseFrame
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Exponential gain in the size of a matching disjoint from all marks. -/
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

variable [Nonempty J] [Fintype V] {B : Finset E}

omit [DecidableEq O] [DecidableEq E] [Fintype V] in
theorem Regular.field_here (hP : Regular P J O δ R σ) (S : Shifts J O)
    (L : Seating V J ρ) (hz : band2 z) (hw : ∀ v, ‖w v‖ ≤ R) (hd : G.Contains A D) :
    Here (plate L) A (field P G S L w z A D) :=
  (assignments S (seated L) hP.matchL hP.setting.inside hP.lam (fun e _ => hz e)
    hP.wide (fun v _ => hw v) hd).here P.β P.g

omit [DecidableEq E] [DecidableEq O] in
theorem Regular.field_stable (hP : Regular P J O δ R σ) (S : Shifts J O)
    (L : Seating V J ρ) (hz : band2 z) (hw : ∀ v, ‖w v‖ ≤ R) (hd : G.Contains A D) :
    StableHeat (plate L) A (field P G S L w z A D) (target J O) :=
  controlled S (seated L) hP.matchL hP.setting.inside hP.lam (fun e _ => hz e)
    hP.wide (fun v _ => hw v) hd hP.positive hP.polydisk hP.temp hP.upper

omit [DecidableEq O] in
theorem Regular.thin [Fintype E] (hP : Regular P J O δ R σ) (hf : ∀ v, Fresh (F v) P.p)
    (G : RouteMap V E) (S : Shifts J O) (L : Seating V J ρ) (B : Finset E) (hz : band2 z) :
    Thin B G.ends (fun D T => surround P G S L F B z D (enabled T))
      (journey P.cap P.p) (markBase J O P.p) (2*δ) := by
  intro T ht I hi D hd
  have hw (v : V) : ‖enabled T v‖ ≤ R := by
    have hr := hP.wide
    rw [enabled]; split <;> simp <;> linarith
  have hh := indoor_in G T D
  obtain ⟨Q,hQ⟩ := hP.field_stable S L hz hw hh
  have hy := hP.field_here S L hz hw hh
  refine hP.payment hf S (fun e _ => hz e) ht hi (sdiff_subset : B \ indoor G T D ⊆ B) D
    hQ hy (normConst_bound _ hP.linkX_nn B.card) ?_
  intro W hw'
  dsimp only
  rw [surround_trace,burst_identity P G S L z ht hi hd hw']

end Cellar.Wire
end Mol
end Plaquette
