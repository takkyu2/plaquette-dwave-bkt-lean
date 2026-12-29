module

public import Plaquette.MolElbowMoving
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Every pair of distinct sites has a thermodynamic limit, stable under changes in the field. -/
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

theorem ink_resolved (hf : Fresh f P.p) (hg : Fresh g P.p) (hl : Usable l)
    (hs : s ∈ fieldBand) (hu : Tendsto θ atTop (𝓝 s)) :
    Resolved (Track.width (vary P σ s) c) (capacity c) l
      (fun n => fieldInk h.length P σ f g n (θ n))
      (fun n => hub (vary P σ (θ n)) r m c) P.β (corner r (f 0)) (corner r (g 0))
      (fun n => scaleD (vary P σ (θ n))) (Horizon.leak (expense P r m c)) (expense P r m c) := by
  filter_upwards [hu.eventually (stays h hs),eventually_ge_atTop (2*l.length)] with n hn hd
  have ht := Rain.shifted h hn.1
  have hx : 2*l.length ≤ Plaquette.side n := by unfold Plaquette.side;omega
  refine ⟨ink_near h hf hg hn n,summable_ink h.length _ f g,fixed P σ (θ n) r m c,
    ⟨_,ht.ink_correct hl hx⟩,?_⟩
  have hy := ht.ink_scope hf hg hl hx
  rw [fixed] at hy
  exact ⟨_,hy⟩

include h in
theorem evolving_pair (hs : s ∈ fieldBand)
    (i j : Copy m) {x y : SpinWave.Point} (hxy : x ≠ y) :
    ∃ z, ∀ θ : ℕ → ℝ, Tendsto θ atTop (𝓝 s) →
      Tendsto (fun n => corr (hub (vary P σ (θ n)) r m c) none P.β
        (corner r i) (corner r j) (SpinWave.place n x) (SpinWave.place n y)) atTop (𝓝 z) := by
  obtain ⟨l,p,hl,hp⟩ := choose_arms hxy
  obtain ⟨f,h₁,hf⟩ := Crown.reserve (J:=Plaquette.Track.Label m) i (enough_labels h.ok)
  obtain ⟨g,h₂,hg⟩ := Crown.reserve (J:=Plaquette.Track.Label m) j (enough_labels h.ok)
  obtain ⟨z,hz⟩ := evolving_signal h hf hg hl hs
  have ht := Rain.shifted h (in_range hs)
  have he : Tendsto (Horizon.leak (expense P r m c)) atTop (𝓝 0) := by
    simpa using Horizon.goes_away (expense P r m c) 0
  refine ⟨z/16,fun θ hu => ?_⟩
  have hh := (ink_resolved h hf hg hl hs hu).follows ht.rate (Rain.reserve ht) h.e.le he (hz θ hu) p
  refine hh.congr' (Eventually.of_forall fun n => ?_)
  dsimp only [Elbow.value]
  rw [h₁,h₂,(hp n).1,(hp n).2]

end Tide
end Track
end Mol
end Plaquette
