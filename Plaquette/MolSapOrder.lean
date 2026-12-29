module

public import Plaquette.MolSapConvex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Thermodynamic density and its unique Legendre parameter. -/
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

variable {k : ℕ} {T v ρ x₀ y₀ : ℝ} {f : ℕ → Copy m}

variable {δ₀ K M L : ℝ} {i D : ℕ}
  (Z₀ : Rain.Zone P B σ δ₀ K M L) (hf : Fresh f P.p)
  (hs : |s-P.γ| < δ₀)

variable {V : ℝ → ℝ} (hv : FullProfile P σ r m c V)

def grandDensity (P : Tuning) (V : ℝ → ℝ) (s : ℝ) := 2*deriv V s/slope P

theorem band_lt (hx : s ∈ fieldBand) : |s| < 201/500 :=
  (abs_le.mpr hx).trans_lt (by norm_num)

include hv in
theorem FullProfile.inner : Profile P σ r m c V :=
  fun _ hx => hv _ (in_range hx)

include h hv in
theorem tangent (hx : s ∈ fieldBand) (hy : |s'| ≤ 201/500) :
    deriv V s * (s'-s) ≤ V s' - V s := by
  have ha := actual_deriv h hv (band_lt hx)
  have hh : s ∈ fields := abs_le.mp (in_range hx)
  have hk : s' ∈ fields := abs_le.mp hy
  rcases lt_trichotomy s s' with ht|rfl|ht
  · have he : deriv V s ≤ _root_.slope V s s' :=
      le_of_tendsto_of_tendsto ha (slope_limit hv hh hk) (Eventually.of_forall
      fun n => (finite_convex P σ n r m c).le_slope_of_hasDerivAt hh hk ht (finite_slope ..))
    rw [slope_def_field] at he
    exact (le_div_iff₀ (sub_pos.mpr ht)).mp he
  · simp
  have he : _root_.slope V s' s ≤ deriv V s :=
    le_of_tendsto_of_tendsto (slope_limit hv hk hh) ha (Eventually.of_forall
    fun n => (finite_convex P σ n r m c).slope_le_of_hasDerivAt hk hh ht (finite_slope ..))
  rw [slope_def_field,div_le_iff₀ (sub_pos.mpr ht)] at he
  linarith

include h hv in
theorem limiting_saddle (hx : s ∈ fieldBand) : minimumAt V (slope P) (grandDensity P V s) s := by
  have hp : 0 < slope P := by linarith [slope_ge h]
  have he : grandDensity P V s/2*slope P = deriv V s := by rw [grandDensity];field_simp
  intro y hy
  rw [he]
  linarith [tangent h hv hx (in_range hy)]

include h hv in
theorem strict_density : StrictMonoOn (grandDensity P V) fieldBand := by
  intro x hx y hy hxy
  have ha := limiting_saddle h hv hx
  have hb := limiting_saddle h hv hy
  have hr : grandDensity P V x ≠ grandDensity P V y := by
    intro he
    rw [he] at ha
    exact hxy.ne (one_min h hv.inner hx hy ha hb)
  apply lt_of_le_of_ne _ hr
  by_contra! hd
  have hp : 0 < slope P := by linarith [slope_ge h]
  have ht := mul_pos (mul_pos (sub_pos.mpr hd) hp) (sub_pos.mpr hxy)
  linarith only [ha y hy,hb x hx,ht]

include h hv in
theorem continuous_density : ContinuousOn (grandDensity P V) fieldBand := by
  intro x hx
  exact (((smooth_interior h hv (band_lt hx)).2.const_mul 2).div_const _).continuousWithinAt

end Tide
end Track
end Mol
end Plaquette
