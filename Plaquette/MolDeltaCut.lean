module

public import Plaquette.MolDeltaMark
public import Plaquette.MolBankMin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Real charge multipliers preserve the winding-removal bound. Keep the extensive normalization explicit. -/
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

variable {X : Matter n r m} {T D : ℝ} {o : Winding}

def strip (P : Tuning) (c : ℝ) (X : Matter n r m) (o : Winding) (f : ℕ → ℝ) :=
  Bank.piece (hub P r m c) none P.β (Bank.marked X f) false o

def prune (P : Tuning) (c : ℝ) (X : Matter n r m) (o : Winding) (f : ℕ → ℝ) :=
  Bank.piece (hub P r m c) none P.β (Bank.marked X f) true o

def gap (p : ℝ) (n : ℕ) := Horizon.leak p n * grant p

include h
theorem restore {y : ℝ}
    (hy : |y/weight P n r m c/emptyW (hub P r m c) none P.β n 0| ≤ Horizon.leak (expense P r m c) n) :
    |y| ≤ gap (expense P r m c) n * weight P n r m c := by
  have hu := center_pos (hub P r m c) none P.β (Seam.grand n r m) h.e.le
  have hv := empty_tail (hub P r m c) none P.β (Seam.grand n r m) h.e.le 0
  simp only [Harmonic.size,Pi.zero_apply,Int.cast_zero,abs_zero,add_zero,mul_zero,Real.exp_zero,mul_one] at hv
  rw [abs_div,abs_div,abs_of_pos hu,div_le_iff₀ hu,abs_of_pos (pos ..),div_le_iff₀ (pos ..)] at hy
  exact hy.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hv) (Horizon.leak_pos ..)) (pos ..).le)

theorem remove (hx : Bank.Visible X) {f : ℕ → ℝ} (hf : ∀ j, |f j| ≤ 1) (o : Winding) :
    |strip P c X o f - prune P c X o f| ≤ gap (expense P r m c) n * weight P n r m c ∧
    (o ∉ Set.range twice → |strip P c X o f| ≤ gap (expense P r m c) n * weight P n r m c) := by
  obtain ⟨p,hp⟩ := Bank.placed_marked (hub P r m c) P.β X hx f
  have hh := Bank.marked_molecule hx hf
  rw [strip,prune,Bank.piece_full,Molecule.piece_cut]
  constructor
  · apply restore h
    rw [sub_div,sub_div]
    exact (Seam.cut_ratio h.cheap
      (le_min_iff.mp h.cutoff).2 h.e.le h.ok.upper n o _ hh p hp).trans (small_charge _ _).1
  intro ho
  obtain ⟨i,hi⟩ := not_twice ho
  apply restore h
  exact (Seam.odd_ratio h.cheap
    (le_min_iff.mp h.cutoff).2 h.e.le h.ok.upper Veil.cap_pos Veil.cap_lt.le n i o hi
    _ hh p hp).trans (small_charge _ _).2

end Tide

end Track
end Mol
end Plaquette
