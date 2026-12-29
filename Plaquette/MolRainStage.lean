module

public import Plaquette.MolRainVolume
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A schedule for all closed and marked even modes in the relevant logarithmic window. -/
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

open Matrix Tensor Plaquette.Lattice Crown
set_option synthInstance.maxSize 4096
variable (P : Tuning) {g C U d μ : ℝ} {i₀ j₀ : Copy m}

variable {δ R₀ σ ε X₀ a₀ : ℝ} {P : Tuning}
  (hP : Regular P (Plaquette.Track.Label m) (Copy m) δ R₀ σ)
  (F : Point n r → ℕ → Copy m)

open Filter Topology Coarse.Choices Seed.Coat Veil
variable {c γ β l₀ : ℝ} {l : Levels}

open Flux
variable {B : Provision c r m} (h : Window P B σ)

open Plaquette.Mol.Cellar.Wire.Vapor
open Plaquette.Cellar.Wire.Vapor (scalar)
namespace Rain
variable {s o d₀ K L M α δ₀ v₀ ε₀ : ℝ}

variable (Z : Zone P B σ δ₀ K M L) (hs : |s-P.γ| < δ₀)

open Test Coarse Coarse.Background
def Stage (n : ℕ) (a : ℝ) :=
  ∃ d l ε, ∃ w₀ : Winding, Stretch a (lengthR d) ∧
    Calibrated n d l w₀ (Choices.tiny a) (other a) ε ∧ ε ≤ 1/100 ∧
    ∀ w, Horizon.near n (twice w) → shortBand n (levels d l) w

theorem stage (ha : Big a₀) : ∀ᶠ n in atTop, Stage n a₀ := by
  obtain ⟨d,hd⟩ := ha.dyadic
  have hu : 0 ≤ Choices.tiny a₀ := (ha.power (-2020)).pos
  have hv : 0 ≤ Choices.other a₀ := (ha.power (-1740)).pos
  filter_upwards [Horizon.band hd.large, Horizon.fits hd.large hu hv] with n hn h
  refine ⟨d,_,_,_,hd,h.1,h.2,fun w hw => hn w (lt_of_le_of_lt (Real.exp_le_exp.mpr ?_) hw)⟩
  rw [size_twice]
  unfold size
  linarith [abs_nonneg (w true:ℝ),abs_nonneg (w false:ℝ)]

abbrev InsertOp (n r m : ℕ) := Sq (Seam.RealIndex n r m)

def cut (P : Tuning) (c : ℝ) (X : InsertOp n r m) (u : Winding) :=
  Seam.cutRecord (hub P r m c) n P.β X u

def record (P : Tuning) (c : ℝ) (σ s : ℝ) (X : InsertOp n r m) (u : Winding) (t : ℝ) :=
  (cut (vary P σ (s+t)) c X u:ℂ)

def factor (K : ℝ) (n r : ℕ) := totalK K n r * totalK K n r * Mist.limitCost n

def AnalyticPair (P : Tuning) (c : ℝ) (σ s K R : ℝ) (X : InsertOp n r m) (u : Winding) : Prop :=
  Air.Pair R (factor K n r) (K*2)
    (record P c σ s (1:InsertOp n r m) 0) (record P c σ s X u)

end Rain


end Track
end Mol
end Plaquette
