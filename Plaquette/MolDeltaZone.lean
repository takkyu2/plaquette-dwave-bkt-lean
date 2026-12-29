module

public import Plaquette.MolDeltaBridge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Cover an entire closed interval of real saddle points, without selecting a limiting saddle. -/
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

open Coarse.Sky
variable {M δ₀ : ℝ}
  (Z₀ : Rain.Zone P B σ δ₀ K M L) (hs : |s-P.γ| < δ₀)
  (hp : Pick P σ n r m c k s)
  (hN : Rain.Stage n (Track.width P c))

variable (he : lowError (expense P r m c) n) (hT : Charge.rate (hub (vary P σ s) r m c) P.β ≤ T)

include Z₀ in
theorem nearby :
    ∀ᶠ n in atTop, ∀ s, |s-P.γ| < δ₀ → ∀ k ∈ Bank.counts (Modes n r m),
      Pick P σ n r m c k s → Bridge (vary P σ s) n r m c k := by
  obtain ⟨T,hT⟩ := rates P σ r m c
  have hv := Brook.effective (M:=tariffR K r) Z₀.valid.rate.pos Z₀.half.1
    (down (expense P r m c)) (by linarith [Z₀.upper,Rain.wide_le (Track.width P c) K] :
      0 ≤ Rain.wide (Track.width P c) K*2)
    (Bank.toll_pos (expense P r m c) T).le
  filter_upwards [large (expense P r m c) r m,low (expense P r m c),Rain.stage Z₀.valid.rate,hv,
    eventually_ge_atTop 53760000]
    with n hn hl htop hh hbig
  intro x hx k hk hp
  exact bridge hn Z₀ hx hp htop hl (hT x (Z₀.center hx).ok.setting.reference.inside) hbig hk hh

theorem compact {p : ℕ → ℝ → Prop}
    (hw : ∀ x : ℝ, |x| ≤ 0.400 → ∃ d : ℝ, 0 < d ∧ ∀ᶠ n in atTop, ∀ y, |y-x| < d → p n y) :
    ∀ᶠ n in atTop, ∀ x : ℝ, |x| ≤ 0.400 → p n x := by
  let S := Set.Icc (-0.400:ℝ) 0.400
  have hs : IsCompact S := isCompact_Icc
  simp only [abs_le]
  apply hs.induction_on (p:=fun U => ∀ᶠ n in atTop, ∀ x ∈ U, p n x)
  · simp
  · intro U V h h'
    filter_upwards [h'] with n hn x hx using hn x (h hx)
  · intro U V hU hV
    filter_upwards [hU,hV] with n hu hv x hx using hx.elim (hu x) (hv x)
  intro x hx
  obtain ⟨d,hd,hw⟩ := hw x (abs_le.mpr hx)
  refine ⟨Metric.ball x d,mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x hd),?_⟩
  simpa only [Metric.mem_ball,Real.dist_eq] using hw

include h in
theorem every :
    ∀ᶠ n in atTop, ∀ s : ℝ, |s| ≤ 0.400 → ∀ k ∈ Bank.counts (Modes n r m),
      Pick P σ n r m c k s → Bridge (vary P σ s) n r m c k := by
  refine compact (fun x hx => ?_)
  have hw := Rain.shifted h (show |x| ≤ 201/500 by linarith)
  obtain ⟨δ₀,K,M,L,hz⟩ := Rain.zone hw (show |x| < 201/500 by linarith)
  exact ⟨δ₀,hz.base,nearby hz⟩

end Tide

end Track
end Mol
end Plaquette
