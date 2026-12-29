module

public import Plaquette.BankJet
public import Plaquette.ScalarOffset
public import Plaquette.TidePick
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The real chemical variation is exactly the finite charge generating polynomial. -/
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

theorem offset (P : Tuning) (σ s y : ℝ) (r m q : ℕ) :
    Bank.Offset (hub (vary P σ s) r m q) (hub (vary P σ y) r m q)
      (chemical (vary P σ y) - chemical (vary P σ s)) :=
  Square.offset_model r m q P.U P.d P.g P.lam (chemical (vary P σ s)) (chemical (vary P σ y))

abbrev Matter (n r m : ℕ) := Op (Mode n (Orb r m))
def series (P : Tuning) (q : ℕ) (X : Matter n r m) (b : Bool) (w : Winding) :=
  Bank.jet (hub P r m q) P.β X b w

theorem analytic (P : Tuning) (q : ℕ) (X : Matter n r m) (b : Bool) (w : Winding) :
    Differentiable ℂ (series P q X b w) := Bank.smooth P.β X b w _

theorem real (P : Tuning) (q : ℕ) (σ s y : ℝ) (X : Matter n r m) (w : Winding) :
    series (vary P σ s) q X true w ↑(slope P * (y-s)) =
      ↑(Rain.cut (vary P σ y) q (block none X) w) := by
  rw [← step P σ,series,show (vary P σ s).β=P.β by rfl,(offset P σ s y r m q).real P.β,Bank.piece_cut];rfl

theorem real_zero (P : Tuning) (σ s y : ℝ) (n r m q : ℕ) :
    series (vary P σ s) q (1:Matter n r m) true 0 ↑(slope P * (y-s)) =
      ↑(zero (vary P σ y) n r m q) := by
  rw [real,one_block];rfl

theorem continuous (P : Tuning) (σ : ℝ) (n r m q : ℕ) :
    Continuous (fun x => zero (vary P σ x) n r m q) := by
  have h := (analytic (vary P σ 0) q (1:Matter n r m) true 0).continuous
  have ht : Continuous (fun x : ℝ =>
      (series (vary P σ 0) q (1:Matter n r m) true 0 ↑(slope P * (x-0))).re) :=
    Complex.continuous_re.comp (h.comp (by fun_prop))
  simpa only [real_zero,Complex.ofReal_re] using ht

end Tide

end Track
end Plaquette
