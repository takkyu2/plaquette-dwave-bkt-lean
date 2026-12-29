module

public import Plaquette.LumenSpec
public import Plaquette.PeakReport
public import Plaquette.Twist
public import Plaquette.SevenWindow
public import Plaquette.WaveSpec
public import Plaquette.SlopeLaw
public import Plaquette.WakeBound

/-! Physical phase statements. The particle-number sequence and every coupling are chosen before taking the volume limit. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
open Filter Topology

namespace Result

def Equilibrium :=
  ∀ {P I E : Type} [Fintype P] [DecidableEq P] [Fintype I] [Fintype E]
    (G : Cell P I E) (n : ℕ) (k : Option ℕ), valid (Mode n P) k →
    ∀ β : ℝ, 0 < β → ∀ i, phaseZ G n k β i 0 = (Z k (H G n) β : ℂ) ∧
      (∀ t : ℝ, (phaseZ G n k β i t).im = 0 ∧ 0 < (phaseZ G n k β i t).re ∧
        DifferentiableAt ℝ (free G n k β i) t) ∧
      HasDerivAt (deriv (free G n k β i)) (stiffness G n k β i) 0

def Powers (c A : ℝ) {n : ℕ} (x y : Site n) (s : ℝ) :=
  A*(1+(R (x-y):ℝ))^(-(1344000/c)) ≤ s ∧ s ≤ 1/3*(1+(R (x-y):ℝ))^(-(1/(64000*c)))

section
variable {P I E : Type} [Fintype P] [DecidableEq P] [Fintype I] [Fintype E] {m : ℕ}
  (G : Cell P I E) (v : Copy m → Fin 4 → P) (k : ℕ → Option ℕ)

def values (β : ℝ) : SpinWave.Boxes (Option (Copy m × Copy m)) :=
  fun n a x y => a.elim (avgCorr G v (k n) β x y)
    (fun p => corr G (k n) β (v p.1) (v p.2) x y)
def FluxLimit (G : Cell P I E) (k : ℕ → Option ℕ) (β : ℝ) :=
  ∀ (φ : ℕ → ℕ) (i : Bool) (K : ℝ), StrictMono φ → 0 < K →
    Tendsto (fun j => stiffness G (φ j) (k (φ j)) β i) atTop (𝓝 (PairLimit.variance K / β)) →
    (∀ b, TendstoUniformly (fun j t =>
        free G (φ j) (k (φ j)) β b t - free G (φ j) (k (φ j)) β b 0)
      (SpinWave.shift β K) atTop) ∧
    TendstoUniformly
      (fun j (p : ℝ × ℝ) => Wake.price G (φ j) (k (φ j)) β p.1 p.2 -
        Wake.price G (φ j) (k (φ j)) β 0 0)
      (fun p : ℝ × ℝ => SpinWave.shift β K p.1 + SpinWave.shift β K p.2) atTop ∧
    Smooth (fun j => Wake.price G (φ j) (k (φ j)) β) β K ∧
    Function.Periodic (SpinWave.shift β K) (2*Real.pi) ∧ SpinWave.shift β K 0 = 0 ∧
      ∀ t : ℝ, 0 < t → t < 2*Real.pi → 0 < SpinWave.shift β K t

def FluxAt (G : Cell P I E) (k : ℕ → Option ℕ) (β K : ℝ) :=
  (∀ b, TendstoUniformly (fun n t => free G n (k n) β b t - free G n (k n) β b 0)
    (SpinWave.shift β K) atTop) ∧
  TendstoUniformly
    (fun n (p : ℝ × ℝ) => Wake.price G n (k n) β p.1 p.2 - Wake.price G n (k n) β 0 0)
    (fun p : ℝ × ℝ => SpinWave.shift β K p.1 + SpinWave.shift β K p.2) atTop ∧
  Smooth (fun n => Wake.price G n (k n) β) β K ∧
  Function.Periodic (SpinWave.shift β K) (2*Real.pi) ∧ SpinWave.shift β K 0 = 0 ∧
    ∀ t : ℝ, 0 < t → t < 2*Real.pi → 0 < SpinWave.shift β K t

def Macroscopic (β c K : ℝ) :=
  let V := values G v k β
  let F := fun n => stiffness G n (k n) β
  ∃ κ, SpinWave.Coupled κ V F β c ∧ SpinWave.Identified id κ F β c K ∧
    (∀ (x y : ∀ n, Site n) (a : ℕ → Option (Copy m × Copy m)),
      Tendsto (fun n => R (x n-y n)) atTop atTop →
      Tendsto (fun n => SpinWave.ratio (R (x n-y n)) (V n (a n) (x n) (y n)))
        atTop (𝓝 (SpinWave.eta K))) ∧
    (∃ W, SpinWave.Local V id W ∧ SpinWave.Profile G k β V W K) ∧
    (∀ (φ : ℕ → ℕ) W, StrictMono φ → SpinWave.Local V φ W → SpinWave.Decay W K) ∧
    FluxAt G k β K ∧ PairScale.Scaling G v k β κ K

def Aligned (β c : ℝ) := ∃ K, Macroscopic G v k β c K

def OrderedPlane (β g c A : ℝ) :=
  (∀ᶠ n in atTop, valid (Mode n P) (k n) ∧
    (∀ i, c*g^2 ≤ stiffness G n (k n) β i ∧ stiffness G n (k n) β i ≤ 113*(c*g^2)) ∧
    ∀ x y : Site n, x ≠ y →
      (∀ i j, Powers c A x y (corr G (k n) β (v i) (v j) x y)) ∧
      Powers c A x y (avgCorr G v (k n) β x y)) ∧
  ∀ i, c*g^2 ≤ liminf (fun n => stiffness G n (k n) β i) atTop

def NormalPlane (β : ℝ) :=
  (∀ᶠ n in atTop, ∀ x y : Site n,
    (∀ i j, |corr G (k n) β (v i) (v j) x y| ≤ 96*(1/2:ℝ)^R (y-x)) ∧
    |avgCorr G v (k n) β x y| ≤ 96*(1/2:ℝ)^R (y-x)) ∧
  (∀ i, Tendsto (fun n => stiffness G n (k n) β i) atTop (𝓝 0)) ∧
  (∀ᶠ n in atTop, Wake.Flat G n (k n) β) ∧ PairScale.Limited G v k β

def Phases (g c A b : ℝ) :=
  ∀ β : ℝ, 0 < β →
    (1 ≤ β*g^2 → β*g^2 ≤ 2 → OrderedPlane G v k β g c A ∧ Aligned G v k β c) ∧
    (β*g^2 ≤ b → NormalPlane G v k β)
end

def loading (r m : ℕ) (j : ℕ → ℕ) (n : ℕ) :=
  (j n:ℝ)/(((4*(2*(m+1))*(2*r+1) : ℕ):ℝ) * (side n:ℝ)^2)

/-- N = r+1, M = 2(m+1), Q = 2q. The electron count has no parity restriction. -/
def Canonical :=
  ∀ᶠ c : ℕ in atTop, ∀ᶠ a : ℕ in atTop, ∀ᶠ m : ℕ in atTop,
    let r := 4*a+3
    let q := (a+1)*c
    0 < c ∧ 2*q+1 < m+1 ∧ ∃ g₀ b : ℝ, 0 < g₀ ∧ 0 < b ∧ b < 1 ∧
    ∀ U d g lam : ℝ, 3/2 ≤ U → U ≤ 3 → -(1/10) ≤ d → d ≤ 13/20 →
    0 < g → g ≤ g₀ → 9/10 ≤ lam → lam ≤ 11/10 →
    ∀ ρ : ℝ, 0.56 ≤ ρ → ρ ≤ 0.94 → ∀ j : ℕ → ℕ, Tendsto (loading r m j) atTop (𝓝 ρ) →
      Phases (Square.model r m q U d g lam 0) (Square.corner r) (fun n => some (j n)) g c (1/300) b

def Crossing (U d X Y : ℝ) :=
  3 ≤ X ∧ X ≤ 6 ∧ 2 ≤ Y ∧ Y ≤ 4 ∧
  (X-2*d)*(X*(X+U)-4*d^2)-8*(2*X+U+4*d) = 0 ∧ ((Y+U)*Y-12)*(Y+2*U)-4*Y = 0

def Grand :=
  ∀ᶠ c : ℕ in atTop, ∀ᶠ a : ℕ in atTop, ∀ᶠ m : ℕ in atTop,
    let r := 4*a+3
    let q := (a+1)*c
    0 < c ∧ 2*q+1 < m+1 ∧ ∃ g₀ b : ℝ, 0 < g₀ ∧ 0 < b ∧ b < 1 ∧
    ∀ U d : ℝ, 3/2 ≤ U → U ≤ 3 → -(1/10) ≤ d → d ≤ 13/20 →
    ∃ X Y : ℝ, Crossing U d X Y ∧ ∀ g lam δ : ℝ,
      0 < g → g ≤ g₀ → 9/10 ≤ lam → lam ≤ 11/10 → |δ| ≤ 12 →
      Phases (Square.model r m q U d g lam ((X-Y)/2 + δ*g^2)) (Square.corner r)
        (fun _ => none) g c (1/300) b

def Molecular :=
  ∀ᶠ c : ℝ in atTop, ∀ᶠ r : ℕ in atTop, ∀ᶠ m : ℕ in atTop,
    0 < c ∧ ∃ g₀ b : ℝ, 0 < g₀ ∧ 0 < b ∧ b < 1 ∧
    ∀ U d μ t α : ℝ, Seven.Region U d μ t α → ∀ ν g : ℝ, |ν| ≤ 11 → 0 < g → g ≤ g₀ →
      Phases (Molecule.model r m U d μ t α g c ν) (Molecule.corner r)
        (fun _ => none) g c (1/520) b
end Result

end Plaquette
