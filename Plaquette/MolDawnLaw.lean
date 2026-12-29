module

public import Plaquette.DawnLocal
public import Plaquette.MolAsterBox
public import Plaquette.MolPanState
public import Plaquette.MolDawnFrames
public import Plaquette.MolElbowFixed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Grand canonical data for the common-width leading coefficient. -/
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

include h

theorem Window.electron_law :
    SpinWave.Law (Result.values (hub P r m c) (corner r) (fun _ => none) P.β)
      (fun n => stiffness (hub P r m c) n none P.β) P.β c := by
  have hC : 1344000 ≤ (c:ℝ) := by linarith [h.great]
  obtain ⟨_,hmin,hmax,_,_,ha'⟩ := h.measured
  apply SpinWave.law_of hC h.e
  intro τ hτ hτ'
  filter_upwards [ha' τ hτ (by linarith only [hτ'])] with n hn
  obtain ⟨_,K,hk,hk',_,_,_,hs,_,hv⟩ := hn
  have hp : 0 < K := lt_of_lt_of_le (by linarith only [hC]) hk
  refine ⟨K,Result.readout hC hk hk' hmin hmax
    (fun i => Result.thin hp hτ (hs.1 i)) ?_⟩
  intro x y hxy
  obtain ⟨h₃,h₄⟩ := hv x y hxy
  exact ⟨fun i j => Result.normalized_of (h₃ i j).1,Result.normalized_of h₄.1⟩

theorem Window.refined :
    Result.Refined (hub P r m c) (corner r) (fun _ => none) P.β := by
  obtain ⟨W,hW⟩ := h.local_limit
  exact Result.shared_shape hW hW h.cell_count h.e h.electron_law h.boxes h.frames
    (Iris.Sevenfold.equal r m _ _ _ _ _ _ _ _ _)

end Track
end Mol
end Plaquette
