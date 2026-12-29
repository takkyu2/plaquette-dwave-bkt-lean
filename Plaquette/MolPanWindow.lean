module

public import Plaquette.MolGrandKit
public import Plaquette.PanState
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! A single set of microscopic parameters for the current representation and seam estimates. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Mol
open scoped Plaquette.Seven

namespace Track
open Plaquette.Track Plaquette.Mol.Cellar Plaquette.Mol.Cellar.Wire Beads Harmonic
open Plaquette.Cellar.Wire (RouteMap tint)
open Molecule (Atom viaF endpt M corner)
variable {n r m : ℕ} {a b : Bool} {x y : Site n} {i j : Fin (r+1)}

variable {e f : Bond n} {p t : Leg n r} {u v : Point n r}

variable (hr : 2 ≤ r) {w : Freq (Leg n r)} {z : Current n}

open Matrix Tensor Crown
set_option synthInstance.maxSize 4096
variable (P : Tuning) {g C U d μ : ℝ} {i₀ j₀ : Copy m}



variable {δ R₀ σ ε X₀ a₀ : ℝ} {P : Tuning}
  (hP : Regular P (Plaquette.Track.Label m) (Copy m) δ R₀ σ)
  (F : Point n r → ℕ → Copy m)

open Filter Topology Coarse.Choices Seed.Coat Veil
variable {c γ β l₀ : ℝ} {l : Levels}


structure Window (P : Tuning) (B : Provision c r m) (σ : ℝ) : Prop where
  large : mega^2 ≤ c
  length : 2 ≤ r
  fits : Cable.ChainFits (capacity c) (r+1)
  lambda : P.lam = coupling c r m
  cutoff : P.g ≤ B.cutoff
  e : 0 < P.β
  count : P.p = B.p
  cap : P.cap = maximumX c r
  ok : Regular P (Label m) (Copy m) B.δ B.R₀ σ

namespace Window
variable {B : Provision c r m} (h : Window P B σ)
include h

theorem rate : Big (width P c) := (width_range h.large h.ok.setting).1

theorem cheap : Seam.Cheap P r m c :=
  ⟨h.ok.matchL,h.length,wired h.lambda,h.ok.lam,h.ok.setting.reference.inside,h.ok.positive,
    (le_min_iff.mp (le_min_iff.mp h.cutoff).2).1⟩

theorem usable (hne : x ≠ y) (i j : Copy m) :
    Raw (hub P r m c) P.β (width P c) (toll c r) (scaleD P)
      (corner r i) (corner r j) x y := by
  have hp := B.prepared
  rw [← h.count,← h.cap] at hp
  obtain ⟨hx,hu⟩ := link_match h.large h.lambda h.ok.setting h.cap
  exact raw h.length h.ok h.cheap.fixed hp hx hu hne i j

end Window

end Track
end Mol
end Plaquette
