module

public import Plaquette.DawnLocal
public import Plaquette.AsterBox
public import Plaquette.PanState
public import Plaquette.DawnFrames
public import Plaquette.ElbowFixed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Grand canonical data for the common-width leading coefficient. -/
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

include h

theorem Window.electron_law :
    SpinWave.Law (Result.values (hub P r m q) (corner r) (fun _ => none) P.β)
      (fun n => stiffness (hub P r m q) n none P.β) P.β c := by
  have hC : 1344000 ≤ (c:ℝ) := by linarith [h.great]
  obtain ⟨_,hmin,hmax,_,_,ha'⟩ := h.measured
  apply SpinWave.law_of hC h.e
  intro τ hτ hτ'
  filter_upwards [ha' τ hτ (by linarith only [hτ'])] with n hn
  obtain ⟨_,K,hk,hk',_,_,hs,_,hv⟩ := hn
  have hp : 0 < K := lt_of_lt_of_le (by linarith only [hC]) hk
  refine ⟨K,Result.readout hC hk hk' (lt_of_lt_of_le (by norm_num) hmin.le) hmax
    (fun i => Result.thin hp hτ (hs.1 i)) ?_⟩
  intro x y hxy
  obtain ⟨h₃,h₄⟩ := hv x y hxy
  exact ⟨fun i j => Result.normalized_of (h₃ i j).1,Result.normalized_of h₄.1⟩

theorem Window.refined :
    Result.Refined (hub P r m q) (corner r) (fun _ => none) P.β := by
  obtain ⟨W,hW⟩ := h.local_limit
  exact Result.shared_shape hW hW h.cell_count h.e h.electron_law h.boxes h.frames
    (Iris.Four.equal r m q _ _ _ _ _ _)

end Track
end Plaquette
