module

public import Plaquette.ElbowExact
public import Plaquette.DawnOrbit

/-! Exact symmetries of the grand-canonical electron-pair traces. -/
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

include h in
theorem Window.frames :
    Alder.Frames (hub P r m q) (corner r) P.β := by
  intro i j l hl
  filter_upwards [eventually_ge_atTop (2*l.length)] with n hn p q₀
  have hx : 2*l.length ≤ side n := hn.trans (Nat.le_add_right _ _)
  have hc := h.ink_correct (f:=fun _ => i) (g:=fun _ => j) hl hx
  exact hc.common (ink_turn h.length B.population) p q₀

end Track
end Plaquette
