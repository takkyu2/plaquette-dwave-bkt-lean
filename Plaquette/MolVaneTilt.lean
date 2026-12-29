module

public import Plaquette.MolRingCommon
public import Plaquette.VaneUniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! The helicity modulus has a unique limit along arbitrary converging sequences of tilts. -/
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
set_option synthInstance.maxSize 4096
variable {a b σ : ℝ} {f g : ℕ → Copy m} (h : Window P B σ)

namespace Tide
open Angular Plaquette.Mol.Cellar.Wire.Vapor
variable {s ρ : ℝ} {θ : ℕ → ℝ} {j : ℕ → ℕ}

open Horizon
include h in
theorem moving_stiffness (hs : s ∈ fieldBand) :
    ∃ z, ∀ i, ∀ θ : ℕ → ℝ, Tendsto θ atTop (𝓝 s) →
      Tendsto (fun n => stiffness (hub (vary P σ (θ n)) r m c) n none P.β i) atTop (𝓝 z) := by
  obtain ⟨f,_,hf⟩ := Crown.reserve (J:=Plaquette.Track.Label m) (false,0) (enough_labels h.ok)
  obtain ⟨u,hu⟩ := fixed_reading h hf hs
  have hx := Rain.shifted h (in_range hs)
  obtain ⟨K,hK,_,hS,_⟩ := fixed_signature (u:=u) hx hf hu
  refine ⟨PairLimit.variance K/P.β,fun i θ hθ => ?_⟩
  let S (n D : ℕ) := reading h.length P σ c f s n (θ n) D
  let F (n : ℕ) := stiffness (hub (vary P σ (θ n)) r m c) n none P.β i
  suffices hh : ∀ t : ℝ, 0 < t → t ≤ 1/100000 → ∀ᶠ n in atTop, ∃ J,
      Stem.Measured S F P.β c t n J ∧ J ∈ (Set.univ : Set ℝ) by
    obtain ⟨J,hJ,_,hs',h₀⟩ := Stem.read_signature h.cell_count h.e isClosed_univ
      (moving_reading h hf hs hθ hu) hh
    rw [hS.unique hs' hK hJ]
    exact h₀
  intro t h₁ h₂
  filter_upwards [hθ.eventually (stays h hs),Stem.few,
    all_molecular (expense P r m c) (bound c) (capacity c) h₁] with n hgood hn hscale
  have hw := Rain.shifted h hgood.1
  have hprep := hscale _ hw.rate (width_range hw.large hw.ok.setting).2.1
  rw [← fixed P σ (θ n) r m c] at hprep
  obtain ⟨ε,htune,hr⟩ := hprep
  have hp := hr _ hw.weight hw.max_weight
  obtain ⟨A,L,z,hz,hsm⟩ := hw.sampled f hf hx.rate (Rain.reserve hx)
    (ready_family h hf hgood n) hn hp.nonneg htune
  obtain ⟨hl',hu',hk⟩ := hw.natural_range hz.2.2.1
  have hc := hw.compare h₁ (by linarith) hk hp (hw.together hz)
  refine ⟨_,⟨hl',hu',hsm,(hc.1 i).trans ?_⟩,Set.mem_univ _⟩
  exact mul_le_mul_of_nonneg_right (by linarith)
    (PairLimit.variance_pos (h.cell_count.trans_le hl')).le

end Tide
end Track
end Mol
end Plaquette
