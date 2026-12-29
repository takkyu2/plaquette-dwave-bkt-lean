module

public import Plaquette.MolTideBox
public import Plaquette.MolRainVolume
public import Plaquette.MolHydroPrice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The edge normalization contributes a pressure uniform in the number of plates. -/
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

theorem bessel {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ Real.log (Circle.I x 0) ∧ Real.log (Circle.I x 0) ≤ x := by
  have hh : HasSum (Circle.I x) (Real.exp x) := by
    apply Complex.hasSum_ofReal.mp
    simpa [Circle.lamp,Circle.wave,one_add_one_eq_two] using Circle.lamp_four x 0
  exact ⟨Real.log_nonneg (Circle.center hx),(Real.log_le_iff_le_exp (Circle.center_pos hx)).mpr
    (hh.summable.le_tsum 0 (fun _ _ => Circle.nonneg hx _) |>.trans_eq hh.tsum_eq)⟩

def middle (l : Levels) (γ : ℝ) := (Cellar.outside l false γ + Cellar.outside l true γ)/2

theorem edge (P : Tuning) (m : ℕ) :
    share P (Label m) (Copy m) =
      (Fintype.card (Copy m) * P.lam^2) * P.b * middle P.l P.γ := by
  simp only [Vapor.share,Vapor.paid,mul_pow,sq (Intra.unitJ _),Intra.unit_sq,Tuning.b,population_eq,middle]
  have hh : 0 < population (Label m) := by linarith [population_min (Label m)]
  field_simp

def edgeRate (c : ℝ) (r : ℕ) := maximumX c r + maximumX c r*2*806

include h in
theorem connect :
    |Real.log (oneEdge P (Label m) (Copy m))| ≤ edgeRate c r := by
  have hx := h.ok.linkX_nn
  obtain ⟨ha,hb⟩ := bessel hx
  have hu := hb.trans ((link_match h.large h.lambda h.ok.setting h.cap).2.trans_eq h.cap)
  rw [oneEdge,Real.log_mul (inv_pos.mpr (Circle.center_pos hx)).ne' (Real.exp_pos _).ne',
    Real.log_inv,Real.log_exp,edge,edgeRate]
  refine (abs_add_le ..).trans (add_le_add (by rwa [abs_neg,abs_of_nonneg ha]) ?_)
  have h₁ : 0 ≤ P.b := by linarith [h.ok.lower]
  have h₂ := h.ok.cost.trans_eq h.cap
  have h₃ : |middle P.l P.γ| ≤ 806 := by
    have hh (i : Bool) := abs_le.mp (Cellar.adjust_cost P.l i h.ok.setting.reference.inside)
    rw [middle,abs_le]
    constructor <;> linarith [hh false,hh true]
  rw [abs_mul,abs_mul,abs_of_nonneg h₁,abs_of_nonneg (show 0 ≤
    (Fintype.card (Copy m):ℝ) * P.lam^2 by positivity)]
  exact mul_le_mul (mul_le_mul h₂ h.ok.upper h₁ (max_nn ..)) h₃
    (abs_nonneg _) (mul_nonneg (max_nn ..) (by norm_num))

end Tide

end Track
end Mol
end Plaquette
