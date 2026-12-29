module

public import Plaquette.MolBarState
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Exact electron number at fixed positive temperature, finite-volume power bounds and thermodynamic stiffness. -/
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
  (hc : Compared (hub P r m c) P.β (scaleD P) K t₁ n)

variable {D₀ : ℕ} {ρ : ℝ} {j₀ : ℕ → ℕ}

def Cold (D₀ : ℕ) (c : ℝ) (G : Cell (Molecule.Orb r m) (Molecule.Inside r m) (Molecule.Channel m)) (β g : ℝ) :=
  0 < slow c ∧ 0 < faster c ∧ faster c < 1/4 ∧
  (∀ᶠ n in atTop, ∀ k, Range n r m k → Physical D₀ c G β g n k) ∧
  ∀ ρ : ℝ, 0.90 ≤ ρ → ρ ≤ 1.10 → ∀ j : ℕ → ℕ, Tendsto (filling r m j) atTop (𝓝 ρ) →
    (∀ᶠ n in atTop, Physical D₀ c G β g n (j n)) ∧
    ∀ i, 0 < liminf (fun n => stiffness G n (some (j n)) β i) atTop

def Detail (c : ℝ) (G : Cell (Molecule.Orb r m) (Molecule.Inside r m) (Molecule.Channel m))
    (l : Levels) (g β : ℝ) :=
  ∀ t : ℝ, 0 < t → t ≤ 1/100000 →
    ∀ᶠ n in atTop, ∀ k, Range n r m k → Gauge c G l g β t n k

theorem Cold.of_detail (hc : mega^2 ≤ c) (hg : 0 < g) (hD : Reached D₀ r m)
    (hd : Detail c G l g β) : Cold D₀ c G β g := by
  have hp : (0:ℝ) < c := (sq_pos_of_pos (Big.pos (show Big mega from le_rfl))).trans_le hc
  obtain ⟨ha,hb⟩ := faster_range hc
  have hv : ∀ᶠ n in atTop, ∀ k, Range n r m k → Physical D₀ c G β g n k := by
    filter_upwards [hd (1/100000) (by norm_num) le_rfl] with n hn k hk
    exact (hn k hk).physical hk hD
  refine ⟨by unfold slow;positivity,ha,hb,hv,?_⟩
  intro ρ hρ hρ' j hj
  have hi : ∀ᶠ n in atTop, Physical D₀ c G β g n (j n) := by
    filter_upwards [band hρ hρ' hj,hv] with n hn ht using ht _ hn
  refine ⟨hi,fun i => ?_⟩
  have hu := isBoundedUnder_of_eventually_le (f:=atTop)
    (u:=fun n => stiffness G n (some (j n)) β i) (hi.mono fun n hn => (hn.2.1 i).2)
  exact lt_of_lt_of_le (by positivity : (0:ℝ) < c*g^2)
    (le_liminf_of_le hu.isCoboundedUnder_ge (hi.mono fun n hn => (hn.2.1 i).1))

end Tide

end Track
end Mol
end Plaquette
