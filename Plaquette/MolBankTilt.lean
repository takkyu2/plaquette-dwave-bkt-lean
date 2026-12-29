module

public import Plaquette.BankJet
public import Plaquette.MolScalarOffset
public import Plaquette.MolTidePick
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The real chemical variation is exactly the finite charge generating polynomial. -/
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

variable {k : ℕ} (hg : P.g ≤ Hydro.cap (Label m)) (ht : Thick c r m)
  (hn : Large (expense P r m c) n r m)

variable {b₀ : Bool} {u₀ : Winding} {K L : ℝ}

theorem offset (P : Tuning) (σ s y : ℝ) (r m : ℕ) (c : ℝ) :
    Bank.Offset (hub (vary P σ s) r m c) (hub (vary P σ y) r m c)
      ((chemical (vary P σ y) - chemical (vary P σ s))*P.g^2) :=
  Molecule.offset_model r m c P.U P.d P.l.μ P.l.t P.l.α P.g (chemical (vary P σ s)) (chemical (vary P σ y))

abbrev Matter (n r m : ℕ) := Op (Mode n (Molecule.Orb r m))
def series (P : Tuning) (c : ℝ) (X : Matter n r m) (b : Bool) (w : Winding) :=
  Bank.jet (hub P r m c) P.β X b w

theorem analytic (P : Tuning) (c : ℝ) (X : Matter n r m) (b : Bool) (w : Winding) :
    Differentiable ℂ (series P c X b w) := Bank.smooth P.β X b w _

theorem real (P : Tuning) (c : ℝ) (σ s y : ℝ) (X : Matter n r m) (w : Winding) :
    series (vary P σ s) c X true w ↑(slope P * (y-s)) =
      ↑(Rain.cut (vary P σ y) c (block none X) w) := by
  rw [← step P σ,series,show (vary P σ s).β=P.β by rfl,(offset P σ s y r m c).real P.β,Molecule.piece_cut];rfl

theorem real_zero (P : Tuning) (σ s y : ℝ) (n r m : ℕ) (c : ℝ) :
    series (vary P σ s) c (1:Matter n r m) true 0 ↑(slope P * (y-s)) =
      ↑(zero (vary P σ y) n r m c) := by
  rw [real,one_block];rfl

theorem continuous (P : Tuning) (σ : ℝ) (n r m : ℕ) (c : ℝ) :
    Continuous (fun x => zero (vary P σ x) n r m c) := by
  have h := (analytic (vary P σ 0) c (1:Matter n r m) true 0).continuous
  have ht : Continuous (fun x : ℝ =>
      (series (vary P σ 0) c (1:Matter n r m) true 0 ↑(slope P * (x-0))).re) :=
    Complex.continuous_re.comp (h.comp (by fun_prop))
  simpa only [real_zero,Complex.ofReal_re] using ht

end Tide

end Track
end Mol
end Plaquette
