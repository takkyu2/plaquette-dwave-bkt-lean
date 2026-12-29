module

public import Plaquette.MolBankTilt
public import Plaquette.MolRainMarked
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Use the actual fugacity variable throughout the disk of holomorphic comparison. -/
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

theorem ext (P : Tuning) (c : ℝ) (σ s R : ℝ) (X : Matter n r m) (w : Winding) :
    Air.Ext R (Rain.record P c σ s (block none X) w)
      (fun z => series (vary P σ s) c X true w (↑(slope P) * z)) := by
  refine ⟨((analytic (vary P σ s) c X true w).comp ((differentiable_const _).mul differentiable_id)).differentiableOn,
    fun t _ => ?_⟩
  have hh := real P c σ s (s+t) X w
  rw [add_sub_cancel_left,Complex.ofReal_mul] at hh
  exact hh

theorem transform {F G : ℂ → ℂ} {R A B u : ℝ} (hu : 1 ≤ u)
    (hk : Air.Fit R A B (fun z => F (u*z)) (fun z => G (u*z))) :
    Air.Fit R A B F G := by
  have hp : 0 < u := by linarith
  have hq : (u:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  intro z hz
  have he : z / (u:ℂ) ∈ Coarse.Sky.disk R := by
    rw [Coarse.Sky.disk,Metric.mem_ball,dist_zero_right,norm_div,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos hp]
    exact (div_le_self (norm_nonneg _) hu).trans_lt (by simpa [Coarse.Sky.disk] using hz)
  simpa only [mul_zero,mul_div_cancel₀ _ hq] using hk _ he

include h in
theorem fit_series {X : Matter n r m} (hr : 0 < L)
    (hh : Rain.AnalyticPair P c σ s K L (block none X) u₀) :
    Air.Fit L (Rain.factor K n r) (K*2)
      (series (vary P σ s) c (1:Matter n r m) true 0) (series (vary P σ s) c X true u₀) := by
  have he := ext P c σ s L (1:Matter n r m) 0
  rw [one_block] at he
  exact transform (by linarith [slope_ge h] : 1 ≤ slope P)
    (Air.Pair.actual hh hr he (ext P c σ s L X u₀))

end Tide

end Track
end Mol
end Plaquette
