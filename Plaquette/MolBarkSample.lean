module

public import Plaquette.StemLimit
public import Plaquette.MolPanPanel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Use the same local probe in the pressure limit and in the finite-volume winding comparison. -/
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

open Flux
variable {B : Provision c r m} (h : Window P B σ)

open Horizon
variable {A₀ H₀ : Errors n} {L₀ K M α : ℝ} {j₁ : ℕ} {z₀ : ℝ}

theorem summable_activity (hr : 2 ≤ r) (P : Tuning) (f : ℕ → Copy m) :
    Summable (activity (n:=n) hr (fun _ => f) P univ) := by
  let G := layout n hr
  let L := installAll n r m
  exact Stem.abs_roll (r:=r) (g:=Plaquette.Mol.Cellar.Wire.extract P G (allShifts m) L (fun _ => f))
    (Plaquette.Mol.Cellar.Wire.extract_laurent P G (allShifts m) L (fun _ => f) _)

theorem Window.sampled (f : ℕ → Copy m) (hf : Fresh f P.p)
    (h₀ : Big a₀) (h₁ : 2*a₀ ≤ capacity c)
    (h₂ : Stem.Ready a₀ (capacity c) (activity (n:=n) h.length (fun _ => f) P))
    (hn : ∀ w, Stem.Little w → Horizon.near n (twice w))
    (he : 0 ≤ ε) (ht : Tune n (width P c) ε) :
    ∃ A L z, AllAt P c r m n A L ε z ∧
      Stem.Samples n (index P c z) (fun D =>
        Stem.signal a₀ D (activity (n:=n) h.length (fun _ => f) P)) := by
  have hA := h.supplied n f hf
  obtain ⟨j,hj,hc⟩ := ht
  have hp := packet_fair hA.1 h.rate
  obtain ⟨z,hz,hh⟩ := hc _ hp.1 hp.2.1 hp.2.2.1
  have hb := h.spare
  have hd := h.path_ready (n:=n) f hf
  have hu := hd.cost h.rate hb
  have hk : 1000 ≤ index P c z := le_trans (by norm_num) (h.natural_range hz).2.2
  exact ⟨_,_,z,⟨hA,he,hz,j,hj,hh⟩,(Stem.readout hu h.rate hA.1 hn hk hj hh).samples
    h₂ h₀ h₁ (summable_activity h.length P f) h.rate hu⟩

end Track
end Mol
end Plaquette
