module

public import Plaquette.MolRootAt
public import Plaquette.MolBarWindow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Follow a convergent sequence of canonical comparison fields through the thermodynamic response. -/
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

variable {a : ℕ → ℝ}

theorem varying_limit (hf : Fresh f P.p) (hs : s ∈ fieldBand) (hu : Tendsto a atTop (𝓝 s)) (D : ℕ) :
    Stem.Limit (fun n => Stem.signal (Track.width (vary P σ s) c) D
      (family h.length P σ f n (a n))) := by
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
  obtain ⟨z,hz⟩ := ht.exists_limit hg
  refine ⟨z,ht.follows hv ?_ hz⟩
  filter_upwards [large (expense P r m c) r m,eventually_ge_atTop (2*(D+1))] with n hn hD
  exact read_follows h hf hg ha hb hu hv hn (D:=D) (by unfold Plaquette.side;omega)

end Tide
end Track
end Mol
end Plaquette
