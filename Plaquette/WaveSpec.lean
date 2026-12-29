module

public import Plaquette.IntegerGauss

/-! The spin-wave exponent and winding response on the very same samples and subsequences. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace SpinWave
open Filter Topology PairLimit
set_option synthInstance.maxSize 4096

abbrev Point := ℤ × ℤ

def place (n : ℕ) (x : Point) : Site n := (x.1,x.2)
def radius (x y : Point) := max (x.1-y.1).natAbs (x.2-y.2).natAbs
def eta (K : ℝ) := 1/(2*Real.pi*K)
def ratio (d : ℕ) (s : ℝ) := -Real.log s / Real.log (1+(d:ℝ))
def Power (K : ℝ) (d : ℕ) (s : ℝ) :=
  1/512*(1+(d:ℝ))^(-eta K) ≤ s ∧ s ≤ 1/3*(1+(d:ℝ))^(-eta K)

variable {X : Type}

abbrev Boxes (X : Type) := ∀ n, X → Site n → Site n → ℝ
abbrev Kernel (X : Type) := X → Point → Point → ℝ

def Bounds (V : Boxes X) (n : ℕ) (K : ℝ) :=
  ∀ x y : Site n, x ≠ y → ∀ a, Power K (R (x-y)) (V n a x y)

def Local (V : Boxes X) (φ : ℕ → ℕ) (G : Kernel X) :=
  ∀ x y : Point, x ≠ y → ∀ a, Tendsto
    (fun i => V (φ i) a (place (φ i) x) (place (φ i) y)) atTop (𝓝 (G a x y))

def Decay (G : Kernel X) (K : ℝ) :=
  (∀ x y : Point, x ≠ y → ∀ a, Power K (radius x y) (G a x y)) ∧
  ∀ (x y : ℕ → Point) (a : ℕ → X), Tendsto (fun i => radius (x i) (y i)) atTop atTop →
    Tendsto (fun i => ratio (radius (x i) (y i)) (G (a i) (x i) (y i))) atTop (𝓝 (eta K))

def Coupled (κ : ℕ → ℝ) (V : Boxes X) (F : ℕ → Bool → ℝ) (β c : ℝ) :=
  (∀ᶠ n in atTop, c ≤ κ n ∧ κ n ≤ 4000*c ∧ Bounds V n (κ n)) ∧
  (∀ b, Tendsto (fun n => β * F n b - variance (κ n)) atTop (𝓝 0)) ∧
  (∀ (x y : ∀ n, Site n) (a : ℕ → X), Tendsto (fun n => R (x n-y n)) atTop atTop →
    Tendsto (fun n => ratio (R (x n-y n)) (V n (a n) (x n) (y n)) - eta (κ n)) atTop (𝓝 0))

def Identified (φ : ℕ → ℕ) (κ : ℕ → ℝ) (F : ℕ → Bool → ℝ) (β c K : ℝ) :=
  c ≤ K ∧ K ≤ 4000*c ∧ 0 < eta K ∧ 0 < variance K / β ∧
  Tendsto (κ ∘ φ) atTop (𝓝 K) ∧
  ∀ b, Tendsto (fun i => F (φ i) b) atTop (𝓝 (variance K / β))

def Law (V : Boxes X) (F : ℕ → Bool → ℝ) (β c : ℝ) :=
  ∃ κ, Coupled κ V F β c ∧
    (∀ φ : ℕ → ℕ, StrictMono φ → ∃ (ψ : ℕ → ℕ) (G : Kernel X), StrictMono ψ ∧ Local V (φ ∘ ψ) G) ∧
    (∀ (φ : ℕ → ℕ) (G : Kernel X), StrictMono φ → Local V φ G →
      ∃ K, Identified φ κ F β c K ∧ Decay G K) ∧
    (∀ (φ : ℕ → ℕ) (b : Bool) (t : ℝ), StrictMono φ → Tendsto (fun i => F (φ i) b) atTop (𝓝 t) →
      ∃ K, Identified φ κ F β c K ∧ t = variance K / β ∧
        (∀ L, 0 < L → t = variance L / β → L = K))

end SpinWave
end Plaquette
