module

public import Plaquette.MolPanEstimate
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Recover the microscopic Josephson coefficient in the stiffness. -/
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


open PairLimit
variable {t : ℝ}

def strength (P : Tuning) := (rates P.l).J * P.r^2

namespace Window
include h

theorem max_weight : scaleD P ≤ 1/4 := by
  have ht := h.ok.setting.reference
  have hh := mul_le_mul (show m0 P.l ≤ 1 by linarith [upper_overlap P.l]) ht.lt.le
    (show 0 ≤ P.r by linarith [ht.radial]) zero_le_one
  rw [scaleD]
  have hv := ampD_min h.ok.matchL ht
  unfold ampD at *
  nlinarith

theorem strength_range : 5 ≤ strength P ∧ strength P ≤ 18 := by
  obtain ⟨h₂,h₆⟩ := (rates P.l).scale
  have h₃ : 0 ≤ (rates P.l).J := by linarith
  have h₄ := h.ok.setting.reference.radial
  have h₅ : 0 ≤ P.r := by linarith
  have h₇ := h.ok.setting.lt
  unfold strength
  constructor
  · refine le_trans (b:=(66.5:ℝ) * (0.28)^2) (by norm_num) ?_
    gcongr
  refine le_trans (b:=(69.7:ℝ) * (1/2)^2) ?_ (by norm_num)
  gcongr

theorem factor :
    2*width P c^2 = P.β * ((c:ℝ)*P.g^2 * strength P) := by
  rw [(width_range h.large h.ok.setting).2.2,squareSize,strength,
    Tuning.jxy,Tuning.b]
  ring

theorem calibrated (ht : t ≤ 1/1000) (hz : z₀ ∈ Theta.interval (width P c))
    (hp : Compared (hub P r m c) P.β (scaleD P) (index P c z₀) t n) (i : Bool) :
    99/100 * ((c:ℝ)*P.g^2 * strength P) ≤ stiffness (hub P r m c) n none P.β i ∧
    stiffness (hub P r m c) n none P.β i ≤ 101/100 * ((c:ℝ)*P.g^2 * strength P) := by
  obtain ⟨_,_,hk⟩ := h.natural_range hz
  have hv := variance_pos (K:=index P c z₀) (by linarith)
  have hu := variance_near hk
  have hm : 1999/1000 * width P c^2 ≤ index P c z₀ ∧
      index P c z₀ ≤ 2001/1000 * width P c^2 := Plaquette.Track.corrected_range h.rate hz
  have hh := mul_le_mul_of_nonneg_right ht hv.le
  have hq := abs_le.mp (hp.1 i)
  constructor <;> apply (mul_le_mul_iff_of_pos_left h.e).mp <;>
    linarith only [hq.1,hq.2,hh,hu.1,hu.2,h.factor,hm.1,hm.2,sq_nonneg (width P c)]

end Window

end Track
end Mol
end Plaquette
