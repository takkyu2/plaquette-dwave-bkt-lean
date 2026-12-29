module

public import Plaquette.BarPair
public import Plaquette.LaceCanonical
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! One charge-sector value of K controls both axes and all sampled distances. -/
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

variable {k : ℕ} (hg : P.g ≤ Hydro.cap (Label m)) (ht : Thick c r m q)
  (hn : Large (expense P r m q) n r m)

variable {b₀ : Bool} {u₀ : Winding} {K L : ℝ}

variable {X : Matter n r m} {T D : ℝ} {o : Winding}

open River
variable (hk : Range n r m k) (hb : Bridge P n r m q k)
  {G : Cell (Orb r m) (Inside r m q) (Channel m q)} {a₁ : ℝ}
  (ha : Bank.Offset G (hub P r m q) a₁)

open Horizon PairLimit
variable {α u₁ z₁ t₁ : ℝ} (h₁ : 0 < t₁) (h₂ : t₁ ≤ 1/100000)
  (he : River.allowance (expense P r m q) (2*bound c) n ≤ t₁)
  (hK : (c:ℝ) ≤ K) (hM : K ≤ bound c)
  (hc : Compared (hub P r m q) P.β (scaleD P) K t₁ n)

def Panel (c : ℕ) (G : Cell (Orb r m) (Inside r m q) (Channel m q))
    (β g α u t : ℝ) (n k : ℕ) :=
  1/144 < α ∧ α ≤ 1/4 ∧ 2 ≤ u ∧ u ≤ 111 ∧
  ∃ K, (c:ℝ) ≤ K ∧ K ≤ bound c ∧ |K-β*((c:ℝ)*g^2*u)| ≤ (β*((c:ℝ)*g^2*u))⁻¹ ∧
    (∀ i, (99/100*((c:ℝ)*g^2*u) ≤ stiffness G n (some k) β i ∧
      stiffness G n (some k) β i ≤ 101/100*((c:ℝ)*g^2*u)) ∧
      |β*stiffness G n (some k) β i - variance K| ≤ 5*t*variance K) ∧
    SpinWave.Controls G (some k) β n K (5*t) ∧
    ∀ x y : Site n, x ≠ y → (∀ i j : Copy m, Sample (observable (corner r i) (corner r j) x y)) →
      (∀ i j, AtPair c K α x y (corr G (some k) β (corner r i) (corner r j) x y)) ∧
      AtPair c K α x y (avgCorr G (corner r) (some k) β x y)

include h hk hb ha h₁ h₂ he
theorem panel (hn : 53760000 ≤ n)
    (hv : Horizon.Prepared (expense P r m q) (bound c) t₁ n (Track.width P c)) :
    Panel c G P.β P.g (scaleD P) (strength P) t₁ n k := by
  obtain ⟨ε,htune,hr⟩ := hv
  have hp := hr _ h.weight h.max_weight
  obtain ⟨A,L,z,ht⟩ := h.all_at hp.nonneg htune
  have hz := ht.2.2.1
  obtain ⟨hl,hu,hk'⟩ := h.natural_range hz
  have hc := h.compare h₁ (by linarith : t₁ ≤ 1/1000) hk' hp (h.together ht)
  refine ⟨h.weight,h.max_weight,h.strength_range.1,h.strength_range.2,_,hl,hu,?_,fun i =>
    ⟨calibrated h hk hb ha h₁ h₂ he hl hu hc hz rfl i,
      response h hk hb ha h₁ h₂ he hl hu hc i⟩,
    fixed_test h hk hb ha h₂ he hl hu (SpinWave.test_bound hp h₁ (by linarith) hk'
      (h.together ht).1 (Odd.grand n r m)),?_⟩
  · rw [← h.factor]
    exact fine h.rate hz
  intro x y hne hh
  exact pairs h hk hb ha h₂ he hl hu hc hn hne hh

end Tide

end Track
end Plaquette
