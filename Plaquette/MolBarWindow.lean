module

public import Plaquette.MolBarPanel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Canonical estimates uniform in the integer electron number, with the physical onsite term retained. -/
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

def neutral (P : Tuning) (r m : ℕ) (c : ℝ) :=
  Molecule.model r m P.U P.d P.l.μ P.l.t P.l.α P.g c 0

theorem model_offset (r m : ℕ) (c U d p t a g μ : ℝ) :
    Bank.Offset (Molecule.model r m U d p t a g c 0)
      (Molecule.model r m U d p t a g c μ) (μ*g^2) := by
  simpa only [sub_zero] using Molecule.offset_model r m c U d p t a g 0 μ

theorem unshift (P : Tuning) (r m : ℕ) (c : ℝ) :
    Bank.Offset (neutral P r m c) (hub P r m c) (chemical P*P.g^2) :=
  model_offset r m c P.U P.d P.l.μ P.l.t P.l.α P.g (chemical P)

def Gauge (c : ℝ) (G : Cell (Molecule.Orb r m) (Molecule.Inside r m) (Molecule.Channel m))
    (l : Levels) (g β t : ℝ) (n k : ℕ) :=
  ∃ γ w s, |γ| ≤ 0.400 ∧ Twins.Range (β*g^2*(Mol.rates l).J) (Mol.rates l) w s γ ∧
    Panel c G β g ((m0 l * s)^2) ((Mol.rates l).J * s^2) t n k

include h hg ht h₁ h₂ in
theorem uniform :
    ∀ᶠ n in atTop, ∀ k, Range n r m k →
      Gauge c (neutral P r m c) P.l P.g P.β t₁ n k := by
  filter_upwards [saddle h hg ht,eventually_ge_atTop 53760000,
    all_molecular (expense P r m c) (bound c) (capacity c) h₁,
    (River.allowance_zero (expense P r m c) (2*bound c)).eventually (ge_mem_nhds h₁)]
    with n hn hbig hu he
  intro k hk
  obtain ⟨s,hs,hw,hb⟩ := hn k hk
  have hv := hu _ hw.rate (width_range hw.large hw.ok.setting).2.1
  rw [← fixed P σ s r m c] at he hv
  exact ⟨s,σ,(vary P σ s).r,hs,hw.ok.setting,
    panel hw hk hb (unshift _ _ _ _) h₁ h₂ he hbig hv⟩

end Tide

end Track
end Mol
end Plaquette
