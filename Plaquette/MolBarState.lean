module

public import Plaquette.MolBarDensity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Physical bounds with no auxiliary parameters in their statement. -/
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

variable {k : ℕ} (hg : P.g ≤ Hydro.cap (Label m)) (ht : Thick c r m)
  (hn : Large (expense P r m c) n r m)

variable {b₀ : Bool} {u₀ : Winding} {K L : ℝ}

variable {X : Matter n r m} {T D : ℝ} {o : Winding}

open River
variable (hk : Range n r m k) (hb : Bridge P n r m c k)
  {G : Cell (Molecule.Orb r m) (Molecule.Inside r m) (Molecule.Channel m)} {a₁ : ℝ}
  (ha : Bank.Offset G (hub P r m c) a₁)

open Horizon PairLimit
variable {α u₁ z₁ t₁ : ℝ} (h₁ : 0 < t₁) (h₂ : t₁ ≤ 1/100000)
  (he : River.allowance (expense P r m c) (2*bound c) n ≤ t₁)
  (hK : c ≤ K) (hM : K ≤ bound c)
  (hc : Compared (hub P r m c) P.β (scaleD P) K t₁ n)

def Between (c : ℝ) (x y : Site n) (s : ℝ) :=
  1/520*(1+(R (x-y):ℝ))^(-faster c) ≤ s ∧ s ≤ 1/3*(1+(R (x-y):ℝ))^(-slow c)

def Physical (D : ℕ) (c : ℝ) (G : Cell (Molecule.Orb r m) (Molecule.Inside r m) (Molecule.Channel m))
    (β g : ℝ) (n k : ℕ) :=
  valid (Modes n r m) (some k) ∧
  (∀ i, c*g^2 ≤ stiffness G n (some k) β i ∧
    stiffness G n (some k) β i ≤ 19*(c*g^2)) ∧
  ∀ x y : Site n, x ≠ y → D ≤ R (x-y) →
    (∀ i j, Between c x y (corr G (some k) β (corner r i) (corner r j) x y)) ∧
      Between c x y (avgCorr G (corner r) (some k) β x y)

def Reached (D r m : ℕ) :=
  ∀ n, ∀ x y : Site n, x ≠ y → D ≤ R (x-y) →
    ∀ i j : Copy m, Sample (observable (corner r i) (corner r j) x y)

theorem reached (r m : ℕ) : Reached 0 r m :=
  fun _ x y hxy _ i j => Or.inr ⟨x,y,hxy,i,j,rfl⟩

theorem Gauge.physical {D : ℕ} {G : Cell (Molecule.Orb r m) (Molecule.Inside r m) (Molecule.Channel m)}
    (h : Gauge c G l g β t₁ n k) (hk : Range n r m k) (hD : Reached D r m) :
    Physical D c G β g n k := by
  obtain ⟨s,w,b,_,_,_,_,hl,hu,K,hK,hM,_,hs,_,hp⟩ := h
  refine ⟨Bank.charge_ok hk.ok,fun i => ?_,fun x y hne hd => ?_⟩
  · obtain ⟨ha,hb⟩ := (hs i).1
    have h₀ : 0 ≤ c := by unfold bound at hM;linarith
    have he : 0 ≤ c*g^2 := by positivity
    constructor <;> linarith only [ha,hb,mul_le_mul_of_nonneg_left hl he,
      mul_le_mul_of_nonneg_left hu he,he]
  obtain ⟨ha,hb⟩ := hp x y hne (hD n x y hne hd)
  exact ⟨fun i j => (ha i j).2,hb.2⟩

end Tide

end Track
end Mol
end Plaquette
