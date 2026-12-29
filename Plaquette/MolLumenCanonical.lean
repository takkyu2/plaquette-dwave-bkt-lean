module

public import Plaquette.MolLumenPath
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! All-pair finite-size profile at every prescribed converging electron density. -/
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

theorem path_tracks (hs : s ∈ fieldBand) (hu : Tendsto θ atTop (𝓝 s))
    {W : SpinWave.Kernel (Option (Copy m × Copy m))}
    (hw : SpinWave.Local (Result.values (hub (vary P σ s) r m c) (corner r)
      (fun _ => none) P.β) id W) :
    Lumen.Tracks (fun n => hub (vary P σ (θ n)) r m c) (corner r) P.β (Result.entries W) := by
  intro i k x y hxy
  obtain ⟨z,hz⟩ := evolving_pair h hs i k hxy
  have he := tendsto_nhds_unique (hz (fun _ => s) tendsto_const_nhds) (hw x y hxy (some (i,k)))
  rw [Result.entries,← he]
  exact hz θ hu

theorem canonical_resolved (hg : P.g ≤ Hydro.cap (Label m)) (ht : Thick c r m)
    (hd : Tendsto (fun n => density n r m (j n)) atTop (𝓝 ρ))
    (hl : 0.90 ≤ ρ) (hu : ρ ≤ 1.10) :
    Result.Resolved (neutral P r m c) (corner r) (fun n => some (j n)) P.β := by
  obtain ⟨s,hs,θ,hθ,hv⟩ := path h hg ht hd hl hu
  obtain ⟨W,hw,hh⟩ := local_pairing h hs hθ hv
  have hx := Rain.shifted h (in_range hs)
  exact Result.resolve hh hw h.enough h.e hx.electron_law hx.boxes hx.frames
    (Iris.Sevenfold.equal r m _ _ _ _ _ _ _ _ _) (path_slice h hv)
    (path_covered h (hv.mono fun _ hn => hn.2.1)) (path_tracks h hs hθ hw)
    (path_width h hs hθ)

end Tide
end Track
end Mol
end Plaquette
