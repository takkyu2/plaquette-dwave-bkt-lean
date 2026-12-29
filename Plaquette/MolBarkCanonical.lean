module

public import Plaquette.MolRootVariable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A unique thermodynamic twist stiffness in every canonical sequence at fixed limiting filling. -/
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

open Horizon

variable {j : ℕ → ℕ}

include h in
theorem canonical_limit (hg : P.g ≤ Hydro.cap (Label m)) (ht : Thick c r m)
    (hd : Tendsto (fun n => density n r m (j n)) atTop (𝓝 ρ)) (hl : 0.90 ≤ ρ) (hu : ρ ≤ 1.10) :
    Stem.Limit (fun n => stiffness (neutral P r m c) n (some (j n)) P.β false) := by
  obtain ⟨s,hs,a,ha,hv⟩ := path h hg ht hd hl hu
  obtain ⟨f,_,hf⟩ := Crown.reserve (J:=Label m) (false,0) (enough_labels h.ok)
  let S (n D : ℕ) := Stem.signal (Track.width (vary P σ s) c) D
    (family h.length P σ f n (a n))
  have hx := Rain.shifted h (in_range hs)
  refine Stem.limit (S:=S) h.cell_count h.e (varying_limit h hf hs ha) ?_
  intro t h₁ h₂
  filter_upwards [hv,ha.eventually (stays h hs),Stem.few,
    all_molecular (expense P r m c) (bound c) (capacity c) h₁,
    (River.allowance_zero (expense P r m c) (2*bound c)).eventually (ge_mem_nhds h₁)]
    with n hh hgood hn hscale he
  have hw := Rain.shifted h hgood.1
  have hprep := hscale _ hw.rate (width_range hw.large hw.ok.setting).2.1
  rw [← fixed P σ (a n) r m c] at he hprep
  obtain ⟨ε,htune,hr⟩ := hprep
  have hp := hr _ hw.weight hw.max_weight
  obtain ⟨A,L,z,hz,hsm⟩ := hw.sampled f hf hx.rate (Rain.reserve hx)
    (ready_family h hf hgood n) hn hp.nonneg htune
  obtain ⟨hl',hu',hk⟩ := hw.natural_range hz.2.2.1
  have hc := hw.compare h₁ (by linarith) hk hp (hw.together hz)
  exact ⟨_,hl',hu',hsm,response hw hh.1 hh.2.2 (unshift _ _ _ _) h₁ h₂ he hl' hu' hc false⟩

end Tide
end Track
end Mol
end Plaquette
