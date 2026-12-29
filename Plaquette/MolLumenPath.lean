module

public import Plaquette.MolLumenGrand
public import Plaquette.MolElbowMatched
public import Plaquette.MolVaneTilt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! The projected electronic Fourier data lie within the same vanishing error budget. -/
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
variable {n r m d : ℕ} {c : ℝ} {P : Tuning} {B : Provision c r m}

open Matrix Tensor Plaquette.Lattice Crown Filter Topology Coarse.Choices Seed.Coat Veil
open Elbow
set_option synthInstance.maxSize 4096
variable {a b σ : ℝ} {l : Form} {f g : ℕ → Copy m} (h : Window P B σ)

namespace Tide
open Angular Plaquette.Mol.Cellar.Wire.Vapor
variable {s ρ : ℝ} {θ : ℕ → ℝ} {j : ℕ → ℕ}

include h

theorem path_slice
    (hv : ∀ᶠ n in atTop, Range n r m (j n) ∧ θ n ∈ fieldBand ∧
      Bridge (vary P σ (θ n)) n r m c (j n)) :
    Lumen.Slice (neutral P r m c) (fun n => some (j n))
      (fun n => hub (vary P σ (θ n)) r m c) (corner r) P.β (expense P r m c) := by
  filter_upwards [hv] with n hn
  have hi := Rain.shifted h (in_range hn.2.1)
  have ha := unshift (vary P σ (θ n)) r m c
  rw [← fixed P σ (θ n) r m c]
  refine ⟨Bank.charge_ok hn.1.ok,closed hi hn.1 hn.2.2 ha,?_⟩
  intro x y hxy i l
  have hs : Sample (observable (corner r i) (corner r l) x y) :=
    Or.inr ⟨x,y,hxy,i,l,rfl⟩
  exact paired_obs hi hn.1 hn.2.2 ha i l hs

theorem path_covered (hv : ∀ᶠ n in atTop, θ n ∈ fieldBand) :
    Lumen.Coverage (fun n => hub (vary P σ (θ n)) r m c) (corner r) P.β
      (expense P r m c) (bound c) := by
  apply Lumen.coverage (b:=capacity c)
  filter_upwards [hv] with n hn
  rw [← fixed P σ (θ n) r m c]
  exact (Rain.shifted h (in_range hn)).calibrate n

theorem path_width (hs : s ∈ fieldBand) (hu : Tendsto θ atTop (𝓝 s))
    (K : ℝ) (hk : Alder.Reads (hub (vary P σ s) r m c) P.β K) :
    Lumen.Reads (fun n => hub (vary P σ (θ n)) r m c) P.β K := by
  obtain ⟨a,ha⟩ := moving_stiffness h hs
  have he := tendsto_nhds_unique (ha false (fun _ => s) tendsto_const_nhds) hk
  rw [Lumen.Reads,← he]
  exact ha _ _ hu

end Tide
end Track
end Mol
end Plaquette
