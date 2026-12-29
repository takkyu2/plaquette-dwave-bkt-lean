module

public import Plaquette.MolTideScale
public import Plaquette.MolRainStage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The retained zero-winding trace is positive and comparable to the physical partition function. -/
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

def zero (P : Tuning) (n r m : ℕ) (c : ℝ) := Rain.cut P c (1:Rain.InsertOp n r m) 0
def bottom (p : ℝ) := least p / 2
def top (p : ℝ) := 2*grant p

theorem down (p : ℝ) : 0 < bottom p := half_pos (Real.exp_pos _)
theorem up (p : ℝ) : 0 < top p := mul_pos (by norm_num) (grant_pos _)

theorem bare_offset (r m : ℕ) (c : ℝ) (U d p t a g μ ν β : ℝ) :
    Harmonic.bare (Molecule.model r m U d p t a g c μ) β =
      Harmonic.bare (Molecule.model r m U d p t a g c ν) β := rfl

theorem fixed (P : Tuning) (σ s : ℝ) (r m : ℕ) (c : ℝ) :
    expense (vary P σ s) r m c = expense P r m c :=
  bare_offset r m c P.U P.d P.l.μ P.l.t P.l.α P.g (chemical (vary P σ s)) (chemical P) P.β

include h in
theorem central (hs : Odd.prefactor (expense P r m c)*Veil.loss n ≤ 1/2) :
    bottom (expense P r m c) * weight P n r m c ≤ zero P n r m c ∧
    zero P n r m c ≤ top (expense P r m c) * weight P n r m c := by
  let G := hub P r m c
  let p := expense P r m c
  let u := emptyW G none P.β n 0
  have hu : 0 < u := center_pos G _ P.β (Seam.grand n r m) h.e.le
  have hv : least p ≤ u := center_bound G _ P.β (Seam.grand n r m) h.e.le
  have hw : u ≤ grant p := by
    refine (le_abs_self _).trans ((empty_tail G none P.β (Seam.grand n r m) h.e.le 0).trans ?_)
    simp [p,expense,G,Harmonic.size]
  have hx : placed G none P.β (1:Rain.InsertOp n r m) 0 :=
    fun j hj i => source_free G none P.β (Seam.grand n r m) hj (Flux.chart i)
  have hh : |u/u-zero P n r m c / weight P n r m c / u| ≤ 1/2 :=
    le_trans (Seam.cut_ratio h.cheap
      (le_min_iff.mp h.cutoff).2 h.e.le h.ok.upper n 0 1 Seam.test_id 0 hx) hs
  rw [div_self hu.ne',abs_le] at hh
  have ha : 1/2 ≤ zero P n r m c / weight P n r m c / u := by linarith
  have hb : zero P n r m c / weight P n r m c / u ≤ 2 := by linarith
  rw [le_div_iff₀ hu,le_div_iff₀ (pos ..)] at ha
  rw [div_le_iff₀ hu,div_le_iff₀ (pos ..)] at hb
  exact ⟨le_trans (mul_le_mul_of_nonneg_right (show bottom p ≤ 1/2*u by
    unfold bottom;linarith) (pos ..).le) ha,
    hb.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw (by norm_num)) (pos ..).le)⟩

end Tide

end Track
end Mol
end Plaquette
