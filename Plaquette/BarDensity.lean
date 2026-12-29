module

public import Plaquette.BarWindow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Spin is counted in the number of modes, but the filling is per physical site. -/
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

def sites (r m : ℕ) := 4*(2*(m+1))*(2*r+1)
def filling (r m : ℕ) (j : ℕ → ℕ) (n : ℕ) :=
  (j n:ℝ)/(sites r m * (Plaquette.side n:ℝ)^2)

theorem sites_eq (r m n : ℕ) :
    sites r m * (Plaquette.side n:ℝ)^2 = 8*size n r m := by
  simp only [size,nodes_eq,sites,pop,Label,ZMod.card]
  push_cast
  ring

theorem band {ρ : ℝ} {j : ℕ → ℕ} (hρ : 0.56 ≤ ρ) (hρ' : ρ ≤ 0.94)
    (hj : Tendsto (filling r m j) atTop (𝓝 ρ)) :
    ∀ᶠ n in atTop, Range n r m (j n) := by
  apply between _ hρ hρ'
  exact hj.congr fun n => by rw [filling,density,sites_eq]

end Tide

end Track
end Plaquette
