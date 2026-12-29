module

public import Plaquette.MolTideCharge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! One volume variable for the physical charge and the pressure error. -/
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

def nodes (n r : ℕ) : ℝ := Fintype.card (Point n r)
def links (n r : ℕ) : ℝ := Fintype.card (Leg n r)
def size (n r m : ℕ) := nodes n r * pop (Label m)
def budget (c : ℝ) (r : ℕ) := 2*(1+tariff (capacity c)) + 2*edgeRate c r

theorem nodes_eq (n r : ℕ) : nodes n r = (Plaquette.side n:ℝ)^2*(2*r+1) := by
  simp [nodes,Point,Fintype.card_prod,sq]

theorem links_eq (n r : ℕ) : links n r = 2*(Plaquette.side n:ℝ)^2*(r+1) := by
  simp [links,Leg,Fintype.card_prod];left;ring

theorem nodes_pos (n r : ℕ) : 0 < nodes n r := by
  rw [nodes_eq];unfold Plaquette.side;positivity

theorem size_pos (n r m : ℕ) : 0 < size n r m :=
  mul_pos (nodes_pos ..) (pop_pos _)

theorem links_nn (n r : ℕ) : 0 ≤ links n r := Nat.cast_nonneg _

theorem links_le (n r : ℕ) : links n r ≤ 2*nodes n r := by
  rw [nodes_eq,links_eq,← mul_assoc]
  gcongr;linarith [Nat.cast_nonneg (α:=ℝ) r]

theorem edge_nn (c : ℝ) (r : ℕ) : 0 ≤ edgeRate c r :=
  add_nonneg (max_nn ..) (by have := max_nn c r; positivity)

theorem fare (n : ℕ) (c : ℝ) (r : ℕ) :
    Angular.cost (capacity c) n + links n r * edgeRate c r ≤ nodes n r * budget c r := by
  have ha : (Fintype.card (Bond n):ℝ) ≤ 2*nodes n r := by
    rw [card_bond,nodes_eq,← mul_assoc]
    push_cast
    exact le_mul_of_one_le_right (by positivity) (by linarith [Nat.cast_nonneg (α:=ℝ) r])
  rw [Angular.cost,budget]
  linarith only [mul_le_mul_of_nonneg_left ha
    (show 0 ≤ 1+tariff (capacity c) by linarith [tariff_pos (capacity c)]),
    mul_le_mul_of_nonneg_right (links_le n r) (edge_nn c r)]

end Tide

end Track
end Mol
end Plaquette
