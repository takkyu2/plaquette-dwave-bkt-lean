module

public import Plaquette.MolJadeFar
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! From distant comparisons to the nearest pair of cells. -/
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

namespace Window
include h
variable {t : ℝ} (hc : Compared (hub P r m c) P.β (scaleD P) K t n)
  (hk : (c:ℝ) ≤ K)
include hc hk

theorem near_far (hd : 13440000 ≤ R (x-y)) (hu : R (x-y) ≤ 40320000) (i j : Copy m) :
    88/100 * scaleD P ≤ corr (hub P r m c) none P.β (corner r i) (corner r j) x y := by
  have hp := scaleD_pos h.ok
  have ha := gain_tiny h.large hk hu
  have he := (hc.2 x y hd i j).1
  rw [← mul_le_mul_iff_right₀ (gain_pos K x y)]
  refine le_trans ?_ he
  refine le_trans (mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ 88/100 * scaleD P)) ?_
  linarith

theorem near_pair (hn : 53760000 ≤ n) (hx : x ≠ y) (hd : R (x-y) ≤ 13440000)
    (i j : Copy m) :
    let s := corr (hub P r m c) none P.β (corner r i) (corner r j) x y
    52/100 * scaleD P ≤ s ∧ s ≤ scaleD P := by
  obtain ⟨u,hx',hx'',hy',hy''⟩ := distant hn hd
  let k : Copy m := (false,0)
  obtain ⟨hb,ht⟩ := h.triangle hx (away hx') (away hy') i j k
  refine ⟨?_,hb⟩
  linarith only [ht,h.near_far hc hk hx' hx'' i k,h.near_far hc hk hy' hy'' j k]

end Window

end Track
end Mol
end Plaquette
