module

public import Plaquette.StemLimit
public import Plaquette.PanPanel
public import Plaquette.RainZone
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Use the same local probe in the pressure limit and in the finite-volume winding comparison. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Track
open Cellar Wire Square Beads Harmonic
variable {n r m q : ℕ} {a b : Bool} {x y : Site n} {i j : Fin (r+1)}

variable {e f : Bond n} {p t : Leg n r} {u v : Point n r}

variable (hr : 2 ≤ r) {w : Freq (Leg n r)} {z : Current n}

open Matrix Tensor Plaquette.Lattice Crown
set_option synthInstance.maxSize 4096
variable (hm : 2*q+1 < m+1) (P : Tuning) {g lam U d μ : ℝ} {i₀ j₀ : Copy m}

variable {δ R₀ σ ε X₀ a₀ : ℝ} {P : Tuning}
  (hP : Regular P (Label m) (ShiftSet q) δ R₀ σ)
  (F : Point n r → ℕ → Copy m)

open Filter Topology Coarse.Choices Seed.Coat Veil
variable {c : ℕ} {γ β : ℝ} {l : Local.Levels} {l₀ : ℝ}

open Flux
variable {B : Provision c r m q} (h : Window P B σ)

open Horizon
variable {A₀ H₀ : Errors n} {L₀ K M α : ℝ} {j₁ : ℕ} {z₀ : ℝ}

theorem summable_activity (hr : 2 ≤ r) (hm : 2*q+1 < m+1) (P : Tuning) (f : ℕ → Copy m) :
    Summable (activity (n:=n) hr hm (fun _ => f) P univ) := by
  let G := layout n hr
  let L := installAll n r m
  exact Stem.abs_roll (r:=r) (g:=Cellar.Wire.extract P G (offsets hm) L (fun _ => f))
    (Cellar.Wire.extract_laurent P G (offsets hm) L (fun _ => f) _)

theorem Window.sampled (f : ℕ → Copy m) (hf : Fresh f P.p)
    (h₀ : Big a₀) (h₁ : 2*a₀ ≤ capacity c)
    (h₂ : Stem.Ready a₀ (capacity c) (activity (n:=n) h.length B.population (fun _ => f) P))
    (hn : ∀ w, Stem.Little w → Horizon.near n (twice w))
    (he : 0 ≤ ε) (ht : Tune n (width P c) ε) :
    ∃ A L z, AllAt P c r m q n A L ε z ∧
      Stem.Samples n (index P c z) (fun D =>
        Stem.signal a₀ D (activity (n:=n) h.length B.population (fun _ => f) P)) := by
  have hA := h.supplied n f hf
  obtain ⟨j,hj,hc⟩ := ht
  have hp := packet_fair hA.1 h.rate
  obtain ⟨z,hz,hh⟩ := hc _ hp.1 hp.2.1 hp.2.2.1
  have hb := Rain.reserve h
  have hd := h.path_ready (n:=n) f hf (Stem.near_self (h.rate.trans (by linarith [h.rate.pos])))
  have hu := hd.cost h.rate hb
  have hk : 1000 ≤ index P c z := le_trans (by norm_num) (h.natural_range hz).2.2
  exact ⟨_,_,z,⟨hA,he,hz,j,hj,hh⟩,(Stem.readout hu h.rate hA.1 hn hk hj hh).samples
    h₂ h₀ h₁ (summable_activity h.length B.population P f) h.rate hu⟩

end Track
end Plaquette
