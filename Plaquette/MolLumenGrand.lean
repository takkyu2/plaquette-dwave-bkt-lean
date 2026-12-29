module

public import Plaquette.MolDawnLaw
public import Plaquette.LumenLocal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Finite-size law for the electronic grand ensemble at fixed parameters. -/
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

theorem Window.enough : 134400000 < (c:ℝ) := by
  have hm := (show Big mega from le_rfl).base
  exact lt_of_lt_of_le (by nlinarith : 134400000 < mega^2) h.large

theorem Window.calibrate (n : ℕ) :
    Lumen.Calibrate (hub P r m c) (corner r) P.β (expense P r m c) (bound c) (capacity c) n := by
  have hs := (width_range h.large h.ok.setting).2.1
  refine ⟨_,scaleD P,h.rate,hs,by linarith only [h.weight],h.max_weight,?_⟩
  intro t ht ht' N l e he hp hn hc
  exact h.four_box ht ht' he hp hn hc

theorem Window.resolved :
    Result.Resolved (hub P r m c) (corner r) (fun _ => none) P.β := by
  obtain ⟨W,hW⟩ := h.local_limit
  exact Result.resolve_grand hW h.enough h.e h.electron_law h.boxes h.frames
    (Iris.Sevenfold.equal r m _ _ _ _ _ _ _ _ _) (Lumen.coverage (Eventually.of_forall h.calibrate))

end Track
end Mol
end Plaquette
