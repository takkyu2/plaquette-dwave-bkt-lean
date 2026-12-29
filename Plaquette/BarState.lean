module

public import Plaquette.BarDensity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Physical bounds with no auxiliary parameters in their statement. -/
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

def Between (c : ℕ) (x y : Site n) (s : ℝ) :=
  1/300*(1+(R (x-y):ℝ))^(-faster c) ≤ s ∧ s ≤ 1/3*(1+(R (x-y):ℝ))^(-slow c)

def Physical (D c : ℕ) (G : Cell (Orb r m) (Inside r m q) (Channel m q))
    (β g : ℝ) (n k : ℕ) :=
  valid (Modes n r m) (some k) ∧
  (∀ i, (c:ℝ)*g^2 ≤ stiffness G n (some k) β i ∧
    stiffness G n (some k) β i ≤ 113*((c:ℝ)*g^2)) ∧
  ∀ x y : Site n, x ≠ y → D ≤ R (x-y) →
    (∀ i j, Between c x y (corr G (some k) β (corner r i) (corner r j) x y)) ∧
      Between c x y (avgCorr G (corner r) (some k) β x y)

def Reached (D r m : ℕ) :=
  ∀ n, ∀ x y : Site n, x ≠ y → D ≤ R (x-y) →
    ∀ i j : Copy m, Sample (observable (corner r i) (corner r j) x y)

theorem reached (r m : ℕ) : Reached 0 r m :=
  fun _ x y hxy _ i j => Or.inr ⟨x,y,hxy,i,j,rfl⟩

theorem Gauge.physical {D : ℕ} {G : Cell (Orb r m) (Inside r m q) (Channel m q)}
    (h : Gauge c G l U d g lam β t₁ n k) (hk : Range n r m k) (hD : Reached D r m) :
    Physical D c G β g n k := by
  obtain ⟨s,w,b,_,_,_,_,hl,hu,K,_,_,_,hs,_,hp⟩ := h
  refine ⟨Bank.charge_ok hk.ok,fun i => ?_,fun x y hne hd => ?_⟩
  · obtain ⟨ha,hb⟩ := (hs i).1
    have he : 0 ≤ (c:ℝ)*g^2 := by positivity
    constructor <;> linarith only [ha,hb,mul_le_mul_of_nonneg_left hl he,
      mul_le_mul_of_nonneg_left hu he,he]
  obtain ⟨ha,hb⟩ := hp x y hne (hD n x y hne hd)
  exact ⟨fun i j => (ha i j).2,hb.2⟩

end Tide

end Track
end Plaquette
