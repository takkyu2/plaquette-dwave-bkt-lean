module

public import Plaquette.ElbowTurn
public import Plaquette.ElbowGraft
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Joint-dependent electronic activities have exact local, geometric and patch consistency. -/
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

variable (hr : 2 ≤ r) (hm : 2*q+1 < m+1)
def ink (hr : 2 ≤ r) (hm : 2*q+1 < m+1) (n : ℕ) (P : Tuning) (f g : ℕ → Copy m) : Elbow.Family n :=
  fun X => activity hr hm (tape r f g X) P

theorem ink_local : Elbow.Local (ink hr hm n P f g) := by
  intro X Y A he j
  have hx (v : Point n r) (hv : v ∈ (layout n hr).support (Cable.strip (Fin (r+1)) A)) :
      tape r f g X v = tape r f g Y v := by
    simp only [tape,he v.1 (supported_near hr hv)]
  have hy : sourceBlock P (installAll n r m) (tape r f g X)
      ((layout n hr).support (Cable.strip (Fin (r+1)) A)) =
      sourceBlock P (installAll n r m) (tape r f g Y)
        ((layout n hr).support (Cable.strip (Fin (r+1)) A)) :=
    pack_congr fun v hv => by simp only [hx v hv]
  simp only [ink,activity,Cellar.Wire.electronic,Beads.roll,Cellar.Wire.extract,hy]

theorem ink_turn : Covariant (ink hr hm n P f g) := by
  intro π₀ T X A u _
  exact T.turn_tape hr hm (physical n r m) P f g X A u

theorem ink_patch : Coherent (ink hr hm d P f g) (ink hr hm n P f g) := by
  intro k X j hj
  simp only [ink,activity,Cellar.Wire.electronic,roll]
  rw [Graft.strip,Graft.extend_spread k r j hj]
  exact Cellar.Wire.Growing.stream_current _ (Track.physical d r m) (Track.physical n r m)
    P (offsets hm) _ _ (tape_map k r f g X) (Graft.route k hr) _

theorem Window.ink_ready (hf : Fresh f P.p) (hg : Fresh g P.p)
    (hn : Fog.Near (capacity c) a (width P c)) :
    Ready a (capacity c) (ink h.length B.population n P f g) := by
  have hc : Cable.ChainFits (capacity c) (Fintype.card (Fin (r+1))) := by simpa using h.fits
  obtain ⟨ha,hb,_⟩ := width_range h.large h.ok.setting h.lambda h.lambda'
  exact ⟨fun X => activity_inputs h.length P _ _ _,ink_local _ _,
    fun X => time_even h.length B.population _,ink_turn _ _,
    fun X => Fog.real_pin ha hb hc hn (h.active _ (tape_fresh hf hg X))⟩

end Track
end Plaquette
