module

public import Plaquette.TideCharge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! One volume variable for the physical charge and the pressure error. -/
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

def nodes (n r : ℕ) : ℝ := Fintype.card (Point n r)
def links (n r : ℕ) : ℝ := Fintype.card (Leg n r)
def size (n r m : ℕ) := nodes n r * pop (Label m)
def budget (c r q : ℕ) := 2*(1+tariff (capacity c)) + 2*edgeRate c r q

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

theorem edge_nn (c r q : ℕ) : 0 ≤ edgeRate c r q :=
  add_nonneg (max_nn ..) (by positivity)

theorem fare (n c r q : ℕ) :
    Angular.cost (capacity c) n + links n r * edgeRate c r q ≤ nodes n r * budget c r q := by
  have ha : (Fintype.card (Bond n):ℝ) ≤ 2*nodes n r := by
    rw [card_bond,nodes_eq,← mul_assoc]
    push_cast
    exact le_mul_of_one_le_right (by positivity) (by linarith [Nat.cast_nonneg (α:=ℝ) r])
  rw [Angular.cost,budget]
  linarith only [mul_le_mul_of_nonneg_left ha
    (show 0 ≤ 1+tariff (capacity c) by linarith [tariff_pos (capacity c)]),
    mul_le_mul_of_nonneg_right (links_le n r) (edge_nn c r q)]

end Tide

end Track
end Plaquette
