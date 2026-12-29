module

public import Plaquette.MolRootPath
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Identify the pressure probe with a ratio of physical, projected electronic traces. -/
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

variable {j₀ : Current n} {w₀ : Winding}

def probe (P : Tuning) (c : ℝ) (f : ℕ → Copy m) (x y : Site n) (w : Winding) :=
  Rain.cut P c (block none (observable (corner r (f 0)) (corner r (f 0)) x y)) (twice w) /
    (scaleD P * zero P n r m c)

theorem probe_eq (hf : Fresh f P.p) (hne : x ≠ y) (hu : Source x y j₀) (hw : dir j₀ = twice w₀) :
    let A := activity (n:=n) h.length (fun _ => f) P
    Stem.offset A j₀ / Arbor.bulk (Track.width P c) A = probe (r:=r) P c f x y w₀ := by
  intro A
  have hb := Rain.reserve h
  have hc : Arbor.Costed (Track.width P c) A :=
    (h.path_ready f hf).cost h.rate hb
  let v := corner r (f 0)
  have hd : Odd.Draw (Track.width P c) (scaleD P*common h.length P n m) x y
      (Cable.coat (Track.width P c) A) (pairWeight (hub P r m c) none P.β v v x y) :=
    Cable.draws _ _ (fun _ ht => target_pair h.length h.ok (fun _ => f) h.cheap.fixed hne ht)
  have he := Seam.draw_cut hd h.rate hc.2.1 (fun _ hh => Height.charged_net
    (source_pair (hub P r m c) none P.β (Seam.grand n r m) v v x y hh)) w₀
  have hs := scaleD_pos h.ok
  have hh := common_pos h.length h.ok n
  rw [Stem.shift_exact h.rate hc hu hw,probe,Rain.cut,he,zero_bulk h n hf]
  rw [← mul_assoc (scaleD P) (common ..),mul_div_mul_left _ _ (mul_pos hs hh).ne']

theorem probe_cont (P : Tuning) (σ : ℝ) (c : ℝ) (f : ℕ → Copy m) (x y : Site n)
    (w : Winding) (hs : scaleD (vary P σ s) ≠ 0)
    (hp : zero (vary P σ s) n r m c ≠ 0) :
    ContinuousAt (fun u => probe (r:=r) (vary P σ u) c f x y w) s := by
  let X : Matter n r m := observable (corner r (f 0)) (corner r (f 0)) x y
  have h₁ := (analytic (vary P σ 0) c X true (twice w)).continuous
  have h₂ : Continuous (fun u : ℝ =>
      (series (vary P σ 0) c X true (twice w) ↑(slope P*(u-0))).re) :=
    Complex.continuous_re.comp (h₁.comp (by fun_prop))
  simp only [real,Complex.ofReal_re] at h₂
  have h₃ : Continuous (fun u => scaleD (vary P σ u)) := by
    simp only [scaleD,ampD,vary]
    fun_prop
  exact h₂.continuousAt.div (h₃.mul (Tide.continuous P σ n r m c)).continuousAt (mul_ne_zero hs hp)

end Tide
end Track
end Mol
end Plaquette
