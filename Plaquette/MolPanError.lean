module

public import Plaquette.MolPanInputs
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Normalization error at arbitrary joint winding. -/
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

open Matrix Tensor Crown
set_option synthInstance.maxSize 4096
variable (P : Tuning) {g C U d μ : ℝ} {i₀ j₀ : Copy m}



variable {δ R₀ σ ε X₀ a₀ : ℝ} {P : Tuning}
  (hP : Regular P (Plaquette.Track.Label m) (Copy m) δ R₀ σ)
  (F : Point n r → ℕ → Copy m)

open Filter Topology Coarse.Choices Seed.Coat Veil
variable {c γ β l₀ : ℝ} {l : Levels}

open Flux
variable {B : Provision c r m} (h : Window P B σ)

open Horizon
variable {A₀ H₀ : Errors n} {L₀ K M α : ℝ} {j₁ : ℕ} {z₀ : ℝ}

def expense (P : Tuning) (r m : ℕ) (c : ℝ) := bare (hub P r m c) P.β

theorem small_charge (p : ℝ) (n : ℕ) :
    Odd.prefactor p * Veil.loss n ≤ Horizon.leak p n ∧
    Odd.prefactor p * Veil.cap ^ side n ≤ Horizon.leak p n := by
  have ht := Veil.cap_pos
  have hh : 0 ≤ Odd.prefactor p := by unfold Odd.prefactor least;positivity
  exact ⟨mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hh,
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Veil.loss_pos n)) hh⟩

namespace Window
include h

theorem both (u : Winding) (hu : u ∉ Set.range twice) :
    |closedRatio (hub P r m c) none P.β n u| ≤ Horizon.leak (expense P r m c) n ∧
    ∀ (x y : Site n) (i j : Copy m), |pairRatio (hub P r m c) none P.β
      (corner r i) (corner r j) x y u| ≤ Horizon.leak (expense P r m c) n := by
  obtain ⟨a,ha⟩ := not_twice hu
  obtain ⟨hc,hp⟩ := Seam.both_odd h.cheap
    (le_min_iff.mp h.cutoff).2 h.e.le h.ok.upper Veil.cap_pos Veil.cap_lt.le n a u ha
  exact ⟨hc.trans (small_charge _ _).2,fun x y i j =>
    (hp _ _ _ _).trans (small_charge _ _).2⟩

theorem free_error (hA : Shared P c r m n A₀ L₀) (u : Winding) :
    |closedRatio (hub P r m c) none P.β n (twice u) -
      Seam.scale (hub P r m c) n P.β L₀ * exactSum (width P c) (packet A₀) 0 0 u| ≤
      Horizon.leak (expense P r m c) n := by
  have hd : Odd.Draw (width P c) (1*L₀) 0 0 A₀ (loops (hub P r m c) none P.β) := by
    rw [one_mul]; exact hA.2.1
  have he := Seam.draw_bound h.cheap
    (le_min_iff.mp h.cutoff).2 h.e.le h.ok.upper h.rate hA.1.2.1 Seam.test_id u hd
      (Seam.unit_source (hub P r m c) n P.β)
  rw [one_mul] at he
  exact he.trans (small_charge _ _).1

theorem initial (hA : Shared P c r m n A₀ L₀) :
    |1-Seam.scale (hub P r m c) n P.β L₀ * exactSum (width P c) (packet A₀) 0 0 0| ≤
      Horizon.leak (expense P r m c) n := by
  have hh := h.free_error hA 0
  rw [closedRatio,show twice 0 = 0 by ext; simp [twice],div_self
    (center_pos _ _ _ (Seam.grand n r m) h.e.le).ne'] at hh
  exact hh

theorem marked_error (hf : Fair (width P c) x y A₀ H₀)
    (hd : Odd.Draw (width P c) (scaleD P * L₀) x y H₀
      (pairWeight (hub P r m c) none P.β (corner r i₀) (corner r j₀) x y)) (u : Winding) :
    |pairRatio (hub P r m c) none P.β (corner r i₀) (corner r j₀) x y (twice u) -
      scaleD P * (Seam.scale (hub P r m c) n P.β L₀ * exactSum (width P c) (packet H₀) x y u)| ≤
      Horizon.leak (expense P r m c) n := by
  exact (Seam.draw_bound h.cheap
    (le_min_iff.mp h.cutoff).2 h.e.le h.ok.upper h.rate hf.2.2.2.2.1
    (Seam.test_pair (corner r i₀) (corner r j₀) x y) u hd
    (fun _ he => Height.charged_net (source_pair (hub P r m c) none P.β
      (Seam.grand n r m) _ _ _ _ he))).trans (small_charge _ _).1

end Window

end Track
end Mol
end Plaquette
