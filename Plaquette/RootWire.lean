module

public import Plaquette.RootPath
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Identify the pressure probe with a ratio of physical, projected electronic traces. -/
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

variable {j₀ : Current n} {w₀ : Winding}

def probe (P : Tuning) (q : ℕ) (f : ℕ → Copy m) (x y : Site n) (w : Winding) :=
  Rain.cut P q (block none (observable (corner r (f 0)) (corner r (f 0)) x y)) (twice w) /
    (scaleD P * zero P n r m q)

theorem probe_eq (hf : Fresh f P.p) (hne : x ≠ y) (hu : Source x y j₀) (hw : dir j₀ = twice w₀) :
    let A := activity (n:=n) h.length B.population (fun _ => f) P
    Stem.offset A j₀ / Arbor.bulk (Track.width P c) A = probe (r:=r) P q f x y w₀ := by
  intro A
  have hb := Rain.reserve h
  have hc : Arbor.Costed (Track.width P c) A :=
    (h.path_ready f hf (Stem.near_self (h.rate.trans (by linarith [h.rate.pos])))).cost h.rate hb
  let v := corner r (f 0)
  have hd : Odd.Draw (Track.width P c) (scaleD P*common h.length P n m q) x y
      (Cable.coat (Track.width P c) A) (pairWeight (hub P r m q) none P.β v v x y) :=
    Cable.draws _ _ (fun _ ht => target_pair h.length B.population h.ok (fun _ => f) hne ht)
  have he := hd.cut h.rate hc.2.1 (fun _ hh => Height.charged_net
    (source_pair (hub P r m q) none P.β (Odd.grand n r m) v v x y hh)) w₀
  have hs := scaleD_pos h.ok
  have hh := common_pos h.length h.ok n
  rw [Stem.shift_exact h.rate hc hu hw,probe,Rain.cut,he,zero_bulk h n hf]
  rw [← mul_assoc (scaleD P) (common ..),mul_div_mul_left _ _ (mul_pos hs hh).ne']

theorem probe_cont (P : Tuning) (σ : ℝ) (q : ℕ) (f : ℕ → Copy m) (x y : Site n)
    (w : Winding) (hs : scaleD (vary P σ s) ≠ 0)
    (hp : zero (vary P σ s) n r m q ≠ 0) :
    ContinuousAt (fun u => probe (r:=r) (vary P σ u) q f x y w) s := by
  let X : Matter n r m := observable (corner r (f 0)) (corner r (f 0)) x y
  have h₁ := (analytic (vary P σ 0) q X true (twice w)).continuous
  have h₂ : Continuous (fun u : ℝ =>
      (series (vary P σ 0) q X true (twice w) ↑(slope P*(u-0))).re) :=
    Complex.continuous_re.comp (h₁.comp (by fun_prop))
  simp only [real,Complex.ofReal_re] at h₂
  have h₃ : Continuous (fun u => scaleD (vary P σ u)) := by
    simp only [scaleD,ampD,vary]
    fun_prop
  exact h₂.continuousAt.div (h₃.mul (Tide.continuous P σ n r m q)).continuousAt (mul_ne_zero hs hp)

end Tide
end Track
end Plaquette
