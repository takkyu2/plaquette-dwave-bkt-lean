module

public import Plaquette.RootThermo
public import Plaquette.RootBulk
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The scalar trace normalization is independent of volume when taken per site. -/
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

def densityFactor (r m : ℕ) := 16 * (2*(r:ℝ)+1) * pop (Label m)

theorem size_eq (n r m : ℕ) :
    16*size n r m = (Plaquette.side n:ℝ)^2 * densityFactor r m := by
  rw [size,nodes_eq,densityFactor]
  ring

def fee (P : Tuning) (r m q : ℕ) := densityFactor r m * Real.log 2 +
    (2*(r:ℝ)+1) * (Real.log (P.singleZ (Label m)) - Real.log (Fintype.card (Room (Label m))) +
      P.β * localEnergy P (Label m)) -
    2*((r:ℝ)+1)*Real.log (oneEdge P (Label m) (ShiftSet q))

theorem log_dim (n r m : ℕ) :
    Real.log (Rain.dim n r m) = 16*size n r m*Real.log 2 := by
  rw [Rain.dim,Fintype.card_finset,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,modes]

theorem scalar_fee (n : ℕ) :
    Real.log (common h.length P n m q) = (Plaquette.side n:ℝ)^2 * fee P r m q := by
  rw [log_common h,log_dim,size_eq,nodes_eq,links_eq,fee]
  ring

theorem zero_bulk (n : ℕ) (hf : Fresh f P.p) :
    zero P n r m q = common h.length P n m q *
      Arbor.bulk (Track.width P c) (activity (n:=n) h.length B.population (fun _ => f) P) := by
  have ha := h.supplied n f hf
  have he := ha.2.1.cut h.rate ha.1.2.1 (Odd.unit_source (hub P r m q) n P.β) 0
  rw [show twice 0=0 by ext;simp [twice]] at he
  exact he

end Tide
end Track
end Plaquette
