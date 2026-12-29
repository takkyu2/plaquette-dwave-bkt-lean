module

public import Plaquette.DawnSpec

/-! The same amplitude in the plane and on finite tori with their electronic winding correction. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace SpinWave
open Filter Topology
open PairLimit
variable {X : Type}

def lattice :=
  (⨆ r : ℕ, (∑ k ∈ range r, 2/(2*(k:ℝ)+1)) - Real.log (1+(r:ℝ))) - Real.log 2 / 2
def Network (R₀ : ∀ n, Site n → Site n → ℝ) :=
  ∀ n x y, ∃ f : Site n → ℝ, R₀ n x y = f x - f y ∧ ∀ z,
    (∑ i : Bool, (2*f z - f (z+step i) - f (z-step i))) =
      (if z = x then 1 else 0) - (if z = y then 1 else 0)
def displaced {n : ℕ} (K : ℝ) (x y : Site n) :=
  let z (i : Bool) (u : Site n) := (coord i u).val / (side n:ℝ)
  ∑' w : Bool → ℤ, Real.exp (-(∑ i, ((w i:ℝ) + (z i y-z i x))^2)/(2*K))
def correct {n : ℕ} (K q r : ℝ) (x y : Site n) :=
  Real.exp (-Real.log q * r) * (∑' j, single K j)^2 /
    (displaced K x y * Real.exp (lattice * eta K))
def Wound {P I E : Type} [Fintype P] [DecidableEq P] [Fintype I] [Fintype E]
    (G : Cell P I E) (k : ℕ → Option ℕ) (β : ℝ) (q : ℕ → ℝ) :=
  ∀ᶠ n in atTop, ∃ c : (Bool → ℤ) → ℝ, 0 < c 0 ∧
    q n = c (fun i => if i then 0 else 2) / c 0 ∧
    ∀ z : Bool → ℂ, HasSum (fun j : Bool → ℤ => Complex.exp (∑ i, z i * (j i:ℂ)) * (c j:ℂ))
      (allTrace (localGen G (k n) β n) (edgeGen G (k n) β)
        (fun e => ((-2*Complex.I * z e.2) • seam e.2) e))
def Profile {P I E : Type} [Fintype P] [DecidableEq P] [Fintype I] [Fintype E]
    (G : Cell P I E) (k : ℕ → Option ℕ) (β : ℝ) (V : Boxes X) (W : Kernel X) (K : ℝ) :=
  ∃ A : ℝ, 0 < A ∧ (1/512*((1:ℝ)/2)^eta K ≤ A ∧ A ≤ 1/3*(2:ℝ)^eta K) ∧
    (∀ x y : ℕ → Point, Tendsto (fun n => radius (x n) (y n)) atTop atTop →
      TendstoUniformly (fun n a => (euclid (x n) (y n))^eta K * W a (x n) (y n))
        (fun _ => A) atTop) ∧
    ∃ q R₀, Wound G k β q ∧ Network R₀ ∧
      Tendsto q atTop (𝓝 (Real.exp (-1/(2*K)))) ∧
      ∀ x y : ∀ n, Site n, Tendsto (fun n => R (x n-y n)) atTop atTop →
        TendstoUniformly (fun n a => correct K (q n) (R₀ n (x n) (y n)) (x n) (y n) *
          V n a (x n) (y n)) (fun _ => A) atTop

end SpinWave
end Plaquette
