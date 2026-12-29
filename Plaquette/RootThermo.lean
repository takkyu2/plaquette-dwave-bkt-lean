module

public import Plaquette.RootPressure
public import Plaquette.RootDiag
public import Plaquette.DeltaSaddle
public import Plaquette.BarkSample
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Strict convexity of the grand pressure uniformly in the full density window. -/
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

def electrons (P : Tuning) (σ : ℝ) (n r m q : ℕ) (x : ℝ) :=
  Charge.field (hub (vary P σ x) r m q) P.β (Bank.seamArg 0 : Bond n → ℝ)

theorem tilted (P : Tuning) (σ : ℝ) (n r m q : ℕ) :
    Charge.Tilt (electrons P σ n r m q) (slope P) := by
  refine ⟨fun _ => Charge.field_herm ..,fun x y i => ?_⟩
  have he := (offset P σ x y r m q).diagonal_change P.β i
  rw [step] at he
  exact he

def normalized (P : Tuning) (σ : ℝ) (n r m q : ℕ) (s : ℝ) :=
  Real.log (weight (vary P σ s) n r m q) / (16*size n r m)

theorem as_mode (P : Tuning) (σ : ℝ) (n r m q : ℕ) :
    normalized P σ n r m q = Charge.perMode (electrons P σ n r m q) := by
  funext s
  rw [Charge.perMode,electrons,Bank.full_mass,
    show Charge.count (Mode n (Orb r m)) = 16*size n r m from modes n r m]
  rfl

theorem count_pos (n r m : ℕ) : 0 < Charge.count (Modes n r m) := by
  rw [Charge.count,modes]
  exact mul_pos (by norm_num) (size_pos ..)

include h in
theorem regularity (n : ℕ) (x y : ℝ) :
    |normalized P σ n r m q x - normalized P σ n r m q y| ≤ slope P*|x-y| := by
  rw [as_mode]
  exact (tilted P σ n r m q).lip (count_pos ..) (by linarith [slope_ge h]) x y

include h in
theorem strict :
    ∃ v : ℝ, 0 < v ∧ ∀ᶠ n in atTop, ConvexOn ℝ (Set.Icc (-0.400:ℝ) 0.400)
      (fun x => normalized P σ n r m q x - v/2*x^2) := by
  obtain ⟨T,hT⟩ := rates P σ r m q
  have ht := Charge.boundT_pos T
  have hp : 0 < slope P := by linarith [slope_ge h]
  refine ⟨slope P ^ 2/(2*Charge.boundT T),by positivity,?_⟩
  filter_upwards [(grows r m).eventually (eventually_ge_atTop (2*Charge.boundT T))] with n hn
  have hc : 2*Charge.boundT T ≤ Charge.count (Modes n r m) := by rw [Charge.count,modes];linarith
  rw [as_mode]
  refine (tilted P σ n r m q).bend (count_pos ..) ?_
  intro x hx
  have hs : |x| ≤ 201/500 := (abs_le.mpr hx).trans (by norm_num)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Charge.uniform_var _ _
    (Bank.seamArg 0 : Bond n → ℝ) (hT x hs) hc) (sq_nonneg (slope P)))
  exact le_of_eq (by ring)

end Tide
end Track
end Plaquette
