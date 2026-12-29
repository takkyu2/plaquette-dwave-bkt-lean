module

public import Plaquette.MolRootVariable
public import Plaquette.RingSignature
public import Plaquette.MolRingPath
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Take the same limiting probes with moving or fixed chemical potential. -/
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

open Matrix Tensor Plaquette.Lattice Crown
set_option synthInstance.maxSize 4096
variable (P : Tuning) {g C U d μ : ℝ} {i₀ j₀ : Copy m}

variable {δ R₀ σ ε X₀ a₀ : ℝ} {P : Tuning}
  (hP : Regular P (Plaquette.Track.Label m) (Copy m) δ R₀ σ)
  (F : Point n r → ℕ → Copy m)

open Filter Topology Coarse.Choices Seed.Coat Veil
variable {c γ β l₀ : ℝ} {l : Levels}

open Flux
variable {B : Provision c r m} (h : Window P B σ)

namespace Tide
open Angular

open Plaquette.Mol.Cellar.Wire.Vapor
variable {s s' : ℝ}

variable {k : ℕ} {T v ρ x₀ y₀ : ℝ} {f : ℕ → Copy m}

variable {δ₀ K M L : ℝ} {i D : ℕ}
  (Z₀ : Rain.Zone P B σ δ₀ K M L) (hf : Fresh f P.p)
  (hs : |s-P.γ| < δ₀)

variable {V : ℝ → ℝ} (hv : FullProfile P σ r m c V)

open Horizon
variable {j : ℕ → ℕ} {a : ℕ → ℝ} {u : ℕ → ℝ}

def reading (hr : 2 ≤ r) (P : Tuning) (σ : ℝ) (c : ℝ)
    (f : ℕ → Copy m) (s : ℝ) (n : ℕ) (x : ℝ) (D : ℕ) :=
  Stem.signal (Track.width (vary P σ s) c) D (family hr P σ f n x)

theorem fixed_reading (hf : Fresh f P.p) (hs : s ∈ fieldBand) :
    ∃ u : ℕ → ℝ, ∀ D, Tendsto
      (fun n => reading h.length P σ c f s n s D) atTop (𝓝 (u D)) := by
  have he : ∀ D, ∃ v, Tendsto
      (fun n => reading h.length P σ c f s n s D) atTop (𝓝 v) :=
    varying_limit h hf hs (a:=fun _ => s) tendsto_const_nhds
  choose u hu using he
  exact ⟨u,hu⟩

theorem moving_reading (hf : Fresh f P.p) (hs : s ∈ fieldBand) (hu : Tendsto a atTop (𝓝 s))
    (hu' : ∀ D, Tendsto (fun n => reading h.length P σ c f s n s D)
      atTop (𝓝 (u D))) (D : ℕ) :
    Tendsto (fun n => reading h.length P σ c f s n (a n) D)
      atTop (𝓝 (u D)) := by
  let F := family h.length P σ f
  let w := Track.width (vary P σ s) c
  let I := Good P c σ w
  have hv : ∀ᶠ n in atTop, I (a n) := hu.eventually (stays h hs)
  have hg : I s := (stays h hs).self_of_nhds
  have hx := Rain.shifted h (in_range hs)
  have ha : Big w := hx.rate
  have hb := Rain.reserve hx
  have hc : ∀ n d, ∀ x, I x → Arbor.Consistent (F d x) (F n x) :=
    fun _ _ _ _ => Graft.molecule h.length _ f
  have he : ∀ᶠ n in atTop, ∀ x, I x → Stem.Ready w (capacity c) (F n x) :=
    Eventually.of_forall fun n _ he => ready_family h hf he n
  have ht := Stem.uniform (H:=F) ha hb hc he D
  refine ht.follows hv ?_ (hu' D)
  filter_upwards [large (expense P r m c) r m,eventually_ge_atTop (2*(D+1))] with n hn hD
  exact read_follows h hf hg ha hb hu hv hn (D:=D) (by unfold Plaquette.side;omega)

end Tide
end Track
end Mol
end Plaquette
