module

public import Plaquette.GrandWidth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The first simultaneous pair and stiffness bounds on an arbitrary fixed-distance sequence. -/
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
def pref (P : Tuning) (c r m q : ℕ) :=
  Seed.Coat.amplitude (bare (hub P r m q) P.β) (width P c) (scaleD P)
def floorS (P : Tuning) (c r m q : ℕ) :=
  least (bare (hub P r m q) P.β) * (reward (width P c) 1 1 0 / 2)
theorem floor_pos (P : Tuning) (c r m q : ℕ) : 0 < floorS P c r m q :=
  mul_pos (Real.exp_pos _) (half_pos (reward_pos _ zero_lt_one _ _))

structure Window (P : Tuning) (B : Provision c r m q) (σ : ℝ) : Prop where
  large : mega^2 ≤ (c:ℝ)
  length : 2 ≤ r
  fits : Cable.ChainFits (capacity c) (r+1)
  links : 4*q = (r+1)*c
  lambda : 9/10 ≤ P.lam
  lambda' : P.lam ≤ 11/10
  cutoff : P.g ≤ B.cutoff
  e : 0 < P.β
  count : P.p = B.p
  ok : Regular P (Label m) (ShiftSet q) B.δ B.R₀ σ

namespace Window
variable {B : Provision c r m q} (h : Window P B σ)
include h

theorem usable (hne : x ≠ y) (i j : Copy m) :
    Cable.Raw (hub P r m q) P.β (width P c) (toll c r) (scaleD P)
      (corner r i) (corner r j) x y := by
  have hp := B.prepared
  rw [← h.count] at hp
  obtain ⟨hx,hu⟩ := link_match h.large h.links h.ok.setting h.lambda h.lambda'
  exact raw h.length B.population h.ok hp hx hu hne i j

theorem sample {D : ℕ} (X Y : ∀ n, Site n) (i j : ℕ → Copy m)
    (hd : ∀ᶠ n in atTop, 13440000 ≤ R (X n - Y n) ∧ R (X n - Y n) ≤ D) :
    ∀ᶠ n in atTop, pref P c r m q * (1+(D:ℝ))^(-Seed.Coat.exponent (width P c)) <
      corr (hub P r m q) none P.β (corner r (i n)) (corner r (j n)) (X n) (Y n) ∧
      |corr (hub P r m q) none P.β (corner r (i n)) (corner r (j n)) (X n) (Y n)| ≤
        (1+(R (Y n-X n):ℝ))^(-eta (hub P r m q) P.β) ∧
      ∀ k, floorS P c r m q < P.β * stiffness (hub P r m q) n none P.β k := by
  obtain ⟨ha,hb,_⟩ := width_range h.large h.ok.setting h.lambda h.lambda'
  refine Cable.observables (X:=X) (Y:=Y) (P:=fun n => corner r (i n)) (T:=fun n => corner r (j n))
    (D:=D) h.ok.matchL (show |P.lam| ≤ 11/10 by
      rw [abs_of_nonneg (by linarith [h.lambda])]; exact h.lambda')
    h.ok.setting.inside h.ok.positive (le_min_iff.mp h.cutoff).2 h.e h.ok.upper ha hb
    h.fits (scaleD_pos h.ok) ?_
  filter_upwards [hd] with n hn
  refine ⟨Or.inr hn.1,hn.2,h.usable ?_ _ _⟩
  intro he
  simp [he,R_zero] at hn

end Window

end Track
end Plaquette
