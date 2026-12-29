module

public import Plaquette.RootWire
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Fixed-volume continuity of each path probe in the varying grand field. -/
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

namespace Tide
open Angular


open Cellar.Wire.Vapor
variable {s s' : ℝ}

variable {k : ℕ} {T v ρ x₀ y₀ : ℝ} {f : ℕ → Copy m}

def family (P : Tuning) (σ : ℝ) (f : ℕ → Copy m) (n : ℕ) (u : ℝ) :=
  activity (n:=n) hr hm (fun _ => f) (vary P σ u)

def Good (P : Tuning) (c : ℕ) (σ a : ℝ) (x : ℝ) :=
  |x| ≤ 201/500 ∧ Fog.Near (capacity c) a (Track.width (vary P σ x) c)

include h in
theorem stays (hx : s ∈ fieldBand) :
    ∀ᶠ u in 𝓝 s, Good P c σ (Track.width (vary P σ s) c) u := by
  have hp : |s| < 201/500 := (abs_le.mpr hx).trans_lt (by norm_num)
  exact Rain.stable (Rain.shifted h hp.le) hp

theorem ready_family (hf : Fresh f P.p) (hg : Good P c σ a₀ s) (n : ℕ) :
    Stem.Ready a₀ (capacity c) (family h.length B.population P σ f n s) :=
  (Rain.shifted h hg.1).path_ready f hf hg.2

theorem probe_at (hf : Fresh f P.p) (hg : Good P c σ a₀ s) (ha : Big a₀)
    (hb : 2*a₀ ≤ capacity c) {j₀ : Current n} {w₀ : Winding}
    (hne : x ≠ y) (hu : Source x y j₀) (hw : dir j₀ = twice w₀) :
    let A := family h.length B.population P σ f n s
    Stem.offset A j₀ / Arbor.bulk a₀ A = probe (r:=r) (vary P σ s) q f x y w₀ := by
  intro A
  have hv := Rain.shifted h hg.1
  have hl := Rain.reserve hv
  have hc := (ready_family h hf hg n).cost ha hb
  have hh := (hv.path_ready (n:=n) f hf
    (Stem.near_self (hv.rate.trans (by linarith [hv.rate.pos])))).cost hv.rate hl
  dsimp only [A]
  rw [Stem.bulk_independent ha hv.rate hc hh]
  exact probe_eq hv hf hne hu hw

end Tide
end Track
end Plaquette
