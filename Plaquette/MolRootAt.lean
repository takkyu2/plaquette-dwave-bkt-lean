module

public import Plaquette.MolRootScope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Finite sums of projected probes follow the finite-volume saddle. -/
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

variable {D : ℕ} {a : ℕ → ℝ}
    (hf : Fresh f P.p) (hg : Good P c σ a₀ s) (ha : Big a₀)
    (hb : 2*a₀ ≤ capacity c) (hu : Tendsto a atTop (𝓝 s))
    (hv : ∀ᶠ l in atTop, Good P c σ a₀ (a l))
    (hn : Large (expense P r m c) n r m)

include hf hg ha hb hu hv hn in
theorem probe_follows (hD : 2*(D+1) ≤ Plaquette.side n) (p : Stem.Mark n) :
    let F := family h.length P σ f n
    Tendsto (fun l => Stem.offset (F (a l)) (Stem.jump D p) / Arbor.bulk a₀ (F (a l)))
      atTop (𝓝 (Stem.offset (F s) (Stem.jump D p) / Arbor.bulk a₀ (F s))) := by
  intro F
  obtain ⟨x,y,he,hs⟩ := Stem.ends p hD
  obtain ⟨w,hw,_⟩ := Stem.jump_flux p hD
  have hne : x ≠ y := fun e => by simp [e,R_zero] at he
  have ht := Rain.shifted h hg.1
  have hh := probe_cont P σ c f x y w (scaleD_pos ht.ok).ne' (valid_zero ht (hn.shift σ s)).ne'
  have hl : Stem.offset (F s) (Stem.jump D p) / Arbor.bulk a₀ (F s) =
      probe (r:=r) (vary P σ s) c f x y w := probe_at h hf hg ha hb hne hs hw
  rw [hl]
  refine (hh.tendsto.comp hu).congr' ?_
  filter_upwards [hv] with l h₁
  exact (probe_at h hf h₁ ha hb hne hs hw).symm

include hf hg ha hb hu hv hn in
theorem read_follows (hD : 2*(D+1) ≤ Plaquette.side n) :
    let F := family h.length P σ f n
    Tendsto (fun l => Stem.signal a₀ D (F (a l))) atTop (𝓝 (Stem.signal a₀ D (F s))) := by
  intro F
  have he (x : ℝ) (hx : Good P c σ a₀ x) :
      Stem.signal a₀ D (F x) =
        (∑ p, Stem.offset (F x) (Stem.jump D p) / Arbor.bulk a₀ (F x)) / (Plaquette.side n:ℝ)^2 :=
    Stem.signal_eq (ready_family h hf hx n) ha hb
      (summable_activity h.length _ f) _
  rw [he s hg]
  refine Tendsto.congr' ?_ ((tendsto_finsetSum univ (fun p _ =>
    probe_follows h hf hg ha hb hu hv hn hD p)).div_const _)
  filter_upwards [hv] with l h₁
  exact (he _ h₁).symm

end Tide
end Track
end Mol
end Plaquette
