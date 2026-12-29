module

public import Plaquette.DawnLaw
public import Plaquette.ElbowCanonical
public import Plaquette.ElbowFixed
public import Plaquette.RingPath
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! The thermodynamic pair kernels of the two ensembles agree at the matched density. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Track
open Cellar Wire Square Beads Harmonic
variable {n r m q d c : ℕ} {P : Tuning} {B : Provision c r m q}

open Matrix Tensor Plaquette.Lattice Crown Filter Topology Coarse.Choices Seed.Coat Veil
open Elbow
set_option synthInstance.maxSize 4096
variable {a b σ : ℝ} {l : Form} {f g : ℕ → Copy m} (h : Window P B σ)

namespace Tide
open Angular Cellar.Wire.Vapor
variable {s ρ : ℝ} {θ : ℕ → ℝ} {j : ℕ → ℕ}

include h in
theorem local_pairing (hs : s ∈ fieldBand)
    (hu : Tendsto θ atTop (𝓝 s))
    (hv : ∀ᶠ n in atTop, Range n r m (j n) ∧ θ n ∈ fieldBand ∧
      Bridge (vary P σ (θ n)) n r m q (j n)) :
    ∃ W, SpinWave.Local (Result.values (hub (vary P σ s) r m q) (corner r)
      (fun _ => none) P.β) id W ∧
      SpinWave.Local (Result.values (neutral P r m q) (corner r) (fun n => some (j n)) P.β) id W := by
  apply Result.shared_local
  intro x y hxy i k
  obtain ⟨z,hz⟩ := evolving_pair h hs i k hxy
  exact ⟨z,hz (fun _ => s) tendsto_const_nhds,filter_pair h hv i k hxy (hz θ hu)⟩

include h in
theorem canonical_local (hg : P.g ≤ Hydro.cap (Label m)) (ht : Thick c r m q)
    (hd : Tendsto (fun n => density n r m (j n)) atTop (𝓝 ρ))
    (hl : 0.56 ≤ ρ) (hu : ρ ≤ 0.94) :
    Result.Refined (neutral P r m q) (corner r)
      (fun n => some (j n)) P.β := by
  obtain ⟨s,hs,θ,hθ,hv⟩ := path h hg ht hd hl hu
  obtain ⟨W,hw,hh⟩ := local_pairing h hs hθ hv
  have hx := Rain.shifted h (in_range hs)
  exact Result.shared_shape hh hw h.cell_count h.e hx.electron_law hx.boxes hx.frames
    (Iris.Four.equal r m q _ _ _ _ _ _)

end Tide
end Track
end Plaquette
