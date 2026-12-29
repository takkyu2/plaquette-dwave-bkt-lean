module

public import Plaquette.MolBarStiff
public import Plaquette.LaceMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Uniform control of all bounded winding tests survives exact particle-number projection. -/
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

open River
variable (hk : Range n r m k) (hb : Bridge P n r m c k)
  {G : Cell (Molecule.Orb r m) (Molecule.Inside r m) (Molecule.Channel m)} {a₁ : ℝ}
  (ha : Bank.Offset G (hub P r m c) a₁)

open Horizon PairLimit
variable {α u₁ z₁ t₁ : ℝ} (h₁ : 0 < t₁) (h₂ : t₁ ≤ 1/100000)
  (he : River.allowance (expense P r m c) (2*bound c) n ≤ t₁)
  (hK : c ≤ K) (hM : K ≤ bound c)

open SpinWave
include h hk hb ha h₂ he hK hM in
theorem fixed_test (hv : Controls (hub P r m c) none P.β n K (4*t₁)) :
    Controls G (some k) P.β n K (5*t₁) := by
  intro f hf
  have hh := hv _ hf
  have hv' := lower h hk ha
  have hp : 0 < K := h.cell_count.trans_le hK
  have hs : |test (hub P r m c) none P.β n f| ≤ 2*bound c := by
    have ht := abs_sub_le (test (hub P r m c) none P.β n f) (SpinWave.mean K f) 0
    rw [sub_zero,sub_zero] at ht
    linarith only [ht,hh,hf.bdd hp,h₂,h.great,hK,hM]
  have ht : Paired (expense P r m c) n
      (fun w => f w * closedRatio G (some k) P.β n w)
      (fun w => f w * closedRatio (hub P r m c) none P.β n w) := by
    intro w
    rw [← mul_sub]
    exact (hf.mul _ _).trans (closed h hk hb ha w)
  have hu := ht.sum (hf.read (G:=G) (Bank.charge_ok hk.ok) P.β)
    (hf.read (G:=hub P r m c) (Seam.grand n r m) P.β)
  have hh' := River.split hv'.1 hv'.2 hu (denom h hk hb ha)
    zero_le_one (scale_one _) (M:=2*bound c) (by rw [one_mul];exact hs)
  rw [one_mul,one_mul] at hh'
  refine (abs_sub_le _ (test (hub P r m c) none P.β n f) _).trans ?_
  linarith only [hh,hh',he]

end Tide
end Track
end Mol
end Plaquette
