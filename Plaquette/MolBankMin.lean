module

public import Plaquette.MolBankFit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! An interior choice for each exact electron count and the vanishing first log variation. -/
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

include h hg ht hn in
theorem center (hk : Range n r m k) : ∃ s, Pick P σ n r m c k s :=
  exists_pick h hg ht hn hk (Tide.continuous P σ n r m c)

def Closed (P : Tuning) (n r m : ℕ) (c : ℝ) := series P c (1:Matter n r m) true 0

theorem atZero (P : Tuning) (n r m : ℕ) (c : ℝ) : Closed P n r m c 0 = ↑(zero P n r m c) := by
  rw [Closed,series,Bank.origin,one_block,Molecule.piece_cut];rfl

include h in
theorem minimum (hp : Pick P σ n r m c k s) :
    let F := Closed (vary P σ s) n r m c
    ∀ᶠ t : ℝ in 𝓝 0, (F t).im = 0 ∧
      Real.log (F 0).re ≤ Real.log (F t).re - k*t := by
  intro F
  have hv : 0 < slope P := by linarith [slope_ge h]
  let x := fun t : ℝ => s + t/slope P
  have hx : Tendsto x (𝓝 0) (𝓝 s) := by
    simpa [x] using (show Continuous x by unfold x;fun_prop).tendsto 0
  have hg : ∀ᶠ y in 𝓝 s, values P σ n r m c k s ≤ values P σ n r m c k y := hp.2
  filter_upwards [hx.eventually hg] with t he
  have hc : F t = ↑(zero (vary P σ (x t)) n r m c) := by
    have he' := real_zero P σ s (x t) n r m c
    rw [show slope P*(x t-s)=t by rw [show x t=s+t/slope P from rfl,add_sub_cancel_left,
      mul_div_cancel₀ _ hv.ne']] at he'
    exact he'
  rw [hc,show F 0 = _ from atZero (vary P σ s) n r m c,Complex.ofReal_im,Complex.ofReal_re,Complex.ofReal_re]
  have hq : (k:ℝ)*slope P*x t = k*slope P*s + k*t := by unfold x;field_simp
  rw [values,values,hq] at he
  exact ⟨rfl,by linarith⟩

end Tide

end Track
end Mol
end Plaquette
