module

public import Plaquette.SapTrace
public import Plaquette.SapBand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The limiting density is measured per Hubbard site, including both spins. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

def electronsPerSite {P I E : Type} [Fintype P] [DecidableEq P] [Fintype I] [Fintype E]
    (G : Cell P I E) (β : ℝ) (n : ℕ) :=
  2 * thermal none (H G n) β (population _) / (Fintype.card (Mode n P):ℝ)

namespace Track
open Cellar Wire Square Beads Harmonic
variable {n r m q : ℕ} {a b : Bool} {x y : Site n} {i j : Fin (r+1)}

variable {e f : Bond n} {p t : Leg n r} {u v : Point n r}

variable (hr : 2 ≤ r) {w : Freq (Leg n r)} {z : Current n}

open Matrix Tensor Plaquette.Lattice Crown
set_option synthInstance.maxSize 4096
variable (hm : 2*q+1 < m+1) (P : Tuning) {g lam U d μ : ℝ} {i₀ j₀ : Copy m}

variable {δ R₀ σ ε X₀ a₀ : ℝ} {P : Tuning}
  (hP : Regular P (Label m) (ShiftSet q) δ R₀ σ)
  (F : Point n r → ℕ → Copy m)

open Filter Topology Coarse.Choices Seed.Coat Veil
variable {c : ℕ} {γ β : ℝ} {l : Local.Levels} {l₀ : ℝ}

open Flux
variable {B : Provision c r m q} (h : Window P B σ)

namespace Tide
open Angular


open Cellar.Wire.Vapor
variable {s s' : ℝ}

variable {k : ℕ} {T v ρ x₀ y₀ : ℝ} {f : ℕ → Copy m}

variable {δ₀ K M L : ℝ} {i D : ℕ}
  (Z₀ : Rain.Zone P B σ δ₀ K M L) (hf : Fresh f P.p)
  (hs : |s-P.γ| < δ₀)

variable {V : ℝ → ℝ} (hv : FullProfile P σ r m q V)

include h hv in
theorem site_limit (hx : |s| < 201/500) :
    Tendsto (electronsPerSite (hub (vary P σ s) r m q) P.β) atTop (𝓝 (grandDensity P V s)) := by
  have hp : 0 < slope P := by linarith [slope_ge h]
  refine Tendsto.congr' ?_ (((actual_deriv h hv hx).const_mul 2).div_const (slope P))
  refine Eventually.of_forall fun n => ?_
  simp only [electronsPerSite,Charge.perSlope,Charge.count,electrons,Bank.occupation]
  field_simp

structure Law (P : Tuning) (σ : ℝ) (r m q : ℕ) (f : ℝ → ℝ) : Prop where
  physical : ∀ s, |s| < 201/500 → Tendsto (electronsPerSite (hub (vary P σ s) r m q) P.β)
    atTop (𝓝 (f s))
  strict : StrictMonoOn f fieldBand
  continuous : ContinuousOn f fieldBand
  error : ∀ s ∈ fieldBand, |f s - (3+2*s)/4| < 0.0012
  exactField : ∀ ρ : ℝ, 0.56 ≤ ρ → ρ ≤ 0.94 → ∃! s, s ∈ fieldBand ∧ f s = ρ

include h hv in
theorem law (hg : P.g ≤ Hydro.cap (Label m)) (ht : Thick c r m q) :
    Law P σ r m q (grandDensity P V) :=
  ⟨fun _ hx => site_limit h hv hx,strict_density h hv,continuous_density h hv,
    fun _ hx => density_error h hv hg ht hx,fun _ hl hu => covers h hv hg ht hl hu⟩

end Tide
end Track
end Plaquette
