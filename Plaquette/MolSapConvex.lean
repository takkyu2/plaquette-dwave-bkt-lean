module

public import Plaquette.MolSapSlope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Convexity transfers the derivative limit to the unprojected electronic Gibbs state. -/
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

def fields := Set.Icc (-(201/500):ℝ) (201/500)
variable {V : ℝ → ℝ}

theorem finite_convex (P : Tuning) (σ : ℝ) (n r m : ℕ) (c : ℝ) :
    ConvexOn ℝ fields (normalized P σ n r m c) := by
  rw [as_mode]
  have he (x : ℝ) (_ : x ∈ fields) :
      0*Charge.count (Modes n r m) ≤ slope P^2 * Charge.var (electrons P σ n r m c x) := by
    rw [zero_mul,Charge.var,Charge.spread]
    exact mul_nonneg (sq_nonneg _) (div_nonneg
      (sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (sq_nonneg _)) (norm_nonneg _))
  simpa [fields] using (tilted P σ n r m c).bend (count_pos ..) he

theorem finite_slope (P : Tuning) (σ : ℝ) (n r m : ℕ) (c : ℝ) (s : ℝ) :
    HasDerivAt (normalized P σ n r m c)
      (Charge.perSlope (electrons P σ n r m c) (slope P) s) s := by
  rw [as_mode]
  exact (tilted P σ n r m c).slope s

theorem slope_limit (hv : FullProfile P σ r m c V) (hx : s ∈ fields)
    (hy : s' ∈ fields) :
    Tendsto (fun n => _root_.slope (normalized P σ n r m c) s s')
      atTop (𝓝 (_root_.slope V s s')) := by
  simp only [slope_def_field]
  exact ((hv _ (abs_le.mpr hy)).sub (hv _ (abs_le.mpr hx))).div_const _

include h in
theorem actual_deriv (hv : FullProfile P σ r m c V) (hx : |s| < 201/500) :
    Tendsto (fun n => Charge.perSlope (electrons P σ n r m c) (slope P) s)
      atTop (𝓝 (deriv V s)) := by
  have ht := hasDerivAt_iff_tendsto_slope.mp (smooth_interior h hv hx).1.hasDerivAt
  have hh : s ∈ fields := abs_le.mp hx.le
  have hm : fields ∈ 𝓝 s := Icc_mem_nhds (abs_lt.mp hx).1 (abs_lt.mp hx).2
  rw [tendsto_order]
  constructor
  · intro u hu
    have he := (ht.mono_left (nhdsLT_le_nhdsNE s)).eventually (lt_mem_nhds hu)
    obtain ⟨y,hy,hy',hh'⟩ := ((show ∀ᶠ y in 𝓝[<] s, y ∈ fields from
      mem_nhdsWithin_of_mem_nhds hm).and ((show ∀ᶠ y in 𝓝[<] s, y < s from self_mem_nhdsWithin).and he)).exists
    change u < _root_.slope V s y at hh'
    rw [slope_comm] at hh'
    filter_upwards [(slope_limit hv hy hh).eventually (lt_mem_nhds hh')] with n hn
    exact lt_of_lt_of_le hn ((finite_convex P σ n r m c).slope_le_of_hasDerivAt
      hy hh hy' (finite_slope ..))
  intro u hu
  have he := (ht.mono_left (nhdsGT_le_nhdsNE s)).eventually (gt_mem_nhds hu)
  obtain ⟨y,hy,hy',hh'⟩ := ((show ∀ᶠ y in 𝓝[>] s, y ∈ fields from
    mem_nhdsWithin_of_mem_nhds hm).and ((show ∀ᶠ y in 𝓝[>] s, s < y from self_mem_nhdsWithin).and he)).exists
  filter_upwards [(slope_limit hv hh hy).eventually (gt_mem_nhds hh')] with n hn
  exact lt_of_le_of_lt ((finite_convex P σ n r m c).le_slope_of_hasDerivAt hh hy hy'
    (finite_slope ..)) hn

end Tide
end Track
end Mol
end Plaquette
