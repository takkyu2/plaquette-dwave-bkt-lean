module

public import Plaquette.MolElbowContinuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! One pressure derivative limit works for every sequence approaching the given field. -/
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

theorem evolving_signal (hf : Fresh f P.p) (hg : Fresh g P.p) (hl : Usable l)
    (hs : s ∈ fieldBand) :
    let w := Track.width (vary P σ s) c
    let F := fieldInk h.length P σ f g
    ∃ z, ∀ θ : ℕ → ℝ, Tendsto θ atTop (𝓝 s) →
      Tendsto (fun n => scaleD (vary P σ (θ n))*Elbow.signal w l (F n (θ n))) atTop (𝓝 z) := by
  intro w F
  let I := Good P c σ w
  have he : I s := (stays h hs).self_of_nhds
  have hx := Rain.shifted h (in_range hs)
  have ha : Big w := hx.rate
  have hb : 2*w ≤ capacity c := Rain.reserve hx
  have hc : ∀ n d, ∀ x, I x → Coherent (F d x) (F n x) :=
    fun _ _ _ _ => ink_patch h.length
  have hr : ∀ᶠ n in atTop, ∀ x, I x → Ready w (capacity c) (F n x) :=
    Eventually.of_forall fun n _ hy => ink_near h hf hg hy n
  have ht := Elbow.uniform (H:=F) ha hb hc hr l
  obtain ⟨z,hz⟩ := ht.exists_limit he
  refine ⟨scaleD (vary P σ s)*z,fun θ hu => ?_⟩
  have hv : ∀ᶠ n in atTop, I (θ n) := hu.eventually (stays h hs)
  have hw : Continuous (fun u => scaleD (vary P σ u)) := by
    simp only [scaleD,ampD,vary]
    fun_prop
  refine ((hw.tendsto s).comp hu).mul (ht.follows hv ?_ hz)
  filter_upwards [large (expense P r m c) r m,eventually_ge_atTop (2*l.length)] with n hn hy
  exact ink_follows h hf hg hl he hu hv hn (by unfold Plaquette.side;omega) ha hb

end Tide
end Track
end Mol
end Plaquette
