module

public import Plaquette.MolRiverMass
public import Plaquette.MolBarReady
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Canonical equilibrium response, compared with the same discrete winding variance. -/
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

include h in
theorem Window.great : 134400000 ≤ (c:ℝ) := by
  have hm := (show Big mega from le_rfl).base
  exact le_trans (by nlinarith : 134400000 ≤ mega^2) h.large

namespace Tide
open Angular

open Plaquette.Mol.Cellar.Wire.Vapor
variable {s s' : ℝ}

variable {k : ℕ} (hg : P.g ≤ Hydro.cap (Label m)) (ht : Thick c r m)
  (hn : Large (expense P r m c) n r m)

variable {b₀ : Bool} {u₀ : Winding} {K L : ℝ}

variable {X : Matter n r m} {T D : ℝ} {o : Winding}

open River
variable (hk : Range n r m k) (hb : Bridge P n r m c k)
  {G : Cell (Molecule.Orb r m) (Molecule.Inside r m) (Molecule.Channel m)} {a₁ : ℝ}
  (ha : Bank.Offset G (hub P r m c) a₁)

open Horizon PairLimit
variable {α u₁ z₁ t₁ : ℝ} (h₁ : 0 < t₁) (h₂ : t₁ ≤ 1/100000)
  (he : River.allowance (expense P r m c) (2*bound c) n ≤ t₁)
  (hK : c ≤ K) (hM : K ≤ bound c)
  (hc : Compared (hub P r m c) P.β (scaleD P) K t₁ n)

include h hk hb ha h₁ h₂ he hK hM hc
theorem response (i : Bool) :
    |P.β*stiffness G n (some k) P.β i - variance K| ≤ 5*t₁*variance K := by
  have hv := variance_near (show 1344000 ≤ K by linarith [h.great])
  have hm : 1 ≤ variance K := by linarith [h.great]
  have ht := abs_le.mp (hc.1 i)
  have hp := mul_le_mul_of_nonneg_right h₂ (show 0 ≤ variance K by linarith)
  have hu : |P.β*stiffness (hub P r m c) n none P.β i| ≤ 2*bound c := by
    rw [abs_le]
    constructor <;> linarith
  have hh := (twist h hk hb ha i hu).trans he
  refine (abs_sub_le _ (P.β*stiffness (hub P r m c) n none P.β i) _).trans ?_
  linarith only [hh,hc.1 i,mul_le_mul_of_nonneg_left hm h₁.le]

theorem calibrated (hz : z₁ ∈ Theta.interval (Track.width P c)) (hz' : K = index P c z₁)
    (i : Bool) :
    99/100*(c*P.g^2 * strength P) ≤ stiffness G n (some k) P.β i ∧
    stiffness G n (some k) P.β i ≤ 101/100*(c*P.g^2 * strength P) := by
  have hv := variance_pos (K:=K) (h.cell_count.trans_le hK)
  have hu := variance_near (show 1344000 ≤ K by linarith [h.great])
  have hm : 1999/1000 * Track.width P c^2 ≤ K ∧
      K ≤ 2001/1000 * Track.width P c^2 := by
    rw [hz'];exact Plaquette.Track.corrected_range h.rate hz
  have hh := mul_le_mul_of_nonneg_right h₂ hv.le
  have hq := abs_le.mp (response h hk hb ha h₁ h₂ he hK hM hc i)
  constructor <;> apply (mul_le_mul_iff_of_pos_left h.e).mp <;>
    linarith only [hq.1,hq.2,hh,hu.1,hu.2,h.factor,hm.1,hm.2,sq_nonneg (Track.width P c)]

end Tide

end Track
end Mol
end Plaquette
