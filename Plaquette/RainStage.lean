module

public import Plaquette.RainVolume
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A schedule for all closed and marked even modes in the relevant logarithmic window. -/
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

open Cellar.Wire.Vapor
namespace Rain
variable {s o d₀ K L M α δ₀ v₀ ε₀ : ℝ}

variable (Z : Zone P B σ δ₀ K M L) (hs : |s-P.γ| < δ₀)

open Test Coarse Coarse.Background
def Stage (n : ℕ) (a : ℝ) :=
  ∃ d l ε, ∃ w₀ : Winding, Stretch a (lengthR d) ∧
    Calibrated n d l w₀ (Choices.tiny a) (other a) ε ∧ ε ≤ 1/100 ∧
    ∀ w, Horizon.near n (twice w) → shortBand n (levels d l) w

theorem stage (ha : Big a₀) : ∀ᶠ n in atTop, Stage n a₀ := by
  obtain ⟨d,hd⟩ := ha.dyadic
  have hu : 0 ≤ Choices.tiny a₀ := (ha.power (-2020)).pos
  have hv : 0 ≤ Choices.other a₀ := (ha.power (-1740)).pos
  filter_upwards [Horizon.band hd.large, Horizon.fits hd.large hu hv] with n hn h
  refine ⟨d,_,_,_,hd,h.1,h.2,fun w hw => hn w (lt_of_le_of_lt (Real.exp_le_exp.mpr ?_) hw)⟩
  rw [size_twice]
  unfold size
  linarith [abs_nonneg (w true:ℝ),abs_nonneg (w false:ℝ)]

abbrev InsertOp (n r m : ℕ) := Sq (Square.RealIndex n r m)

def cut (P : Tuning) (q : ℕ) (X : InsertOp n r m) (u : Winding) :=
  Odd.cutRecord (hub P r m q) n P.β X u

def record (P : Tuning) (q : ℕ) (σ s : ℝ) (X : InsertOp n r m) (u : Winding) (t : ℝ) :=
  (cut (vary P σ (s+t)) q X u:ℂ)

def factor (K : ℝ) (n r : ℕ) := totalK K n r * totalK K n r * Mist.limitCost n

def AnalyticPair (P : Tuning) (q : ℕ) (σ s K R : ℝ) (X : InsertOp n r m) (u : Winding) : Prop :=
  Air.Pair R (factor K n r) (K*2)
    (record P q σ s (1:InsertOp n r m) 0) (record P q σ s X u)

end Rain


end Track
end Plaquette
