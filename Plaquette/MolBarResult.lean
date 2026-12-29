module

public import Plaquette.MolLumenCanonical
public import Plaquette.MolBarCold
public import Plaquette.MolBarkCanonical
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Canonical molecular BKT bounds for every particle sequence in the stated density interval. -/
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

def MolecularCold (c : ℝ) (r m : ℕ) (l : Levels) (g β : ℝ) :=
  let G := Molecule.model r m l.U l.d l.μ l.t l.α g c 0
  Cold 0 c G β g ∧ Detail c G l g β ∧
    ∀ ρ : ℝ, 0.90 ≤ ρ → ρ ≤ 1.10 → ∀ j : ℕ → ℕ,
      Tendsto (filling r m j) atTop (𝓝 ρ) →
      Stem.Limit (fun n => stiffness G n (some (j n)) β false) ∧
      Result.Resolved G (corner r) (fun n => some (j n)) β

theorem at_zero (B : Provision c r m) (hc : mega^2 ≤ c) (hr : 2 ≤ r)
    (hN : Cable.ChainFits (capacity c) (r+1)) (hd : Thick c r m) (l : Levels)
    (hg : 0 < g) (ht : g ≤ B.cutoff) (hu : g ≤ Hydro.cap (Label m)) (hβ : 0 < β)
    (hb : 1 ≤ β*g^2) (hb' : β*g^2 ≤ 2) : MolecularCold c r m l g β := by
  obtain ⟨w,s,hs⟩ := Twins.ranges (Mol.rates l) hb hb' (γ:=0) (by norm_num)
  let P : Tuning := ⟨l,l.U,l.d,0,coupling c r m,β,g,s,B.p,maximumX c r⟩
  have hv : Regular P (Label m) (Copy m) B.δ B.R₀ w :=
    B.prepared.regular ⟨rfl,rfl⟩ hs (B.unit.trans (by norm_num))
      ((count_unit ((sq_nonneg _).trans hc) r m).le.trans (intensity_le hc r)) hg.le
      (le_min_iff.mp ht).1 hβ.le hb hb'
  have hw : Window P B w := ⟨hc,hr,hN,rfl,ht,hβ,rfl,rfl,hv⟩
  have he : Detail c (neutral P r m c) l g β := fun _ h₁ h₂ => uniform hw hu hd h₁ h₂
  refine ⟨Cold.of_detail hc hg (reached r m) he,he,?_⟩
  intro ρ hl₀ hu₀ j hj
  have hdens : Tendsto (fun n => density n r m (j n)) atTop (𝓝 ρ) :=
    hj.congr fun n => by rw [filling,density,sites_eq]
  exact ⟨canonical_limit hw hu hd hdens hl₀ hu₀,canonical_resolved hw hu hd hdens hl₀ hu₀⟩

def Certified (c : ℝ) (r m : ℕ) :=
  ∃ g₀ : ℝ, 0 < g₀ ∧ ∀ U d μ t α : ℝ, Seven.Region U d μ t α →
    ∃ l : Levels, l.U = U ∧ l.d = d ∧ l.μ = μ ∧ l.t = t ∧ l.α = α ∧
      ∀ g : ℝ, 0 < g → g ≤ g₀ → ∀ β : ℝ, 0 < β → 1 ≤ β*g^2 → β*g^2 ≤ 2 →
        MolecularCold c r m l g β

theorem certified (B : Provision c r m) (hc : mega^2 ≤ c) (hr : 2 ≤ r)
    (hN : Cable.ChainFits (capacity c) (r+1)) (hd : Thick c r m) :
    Certified c r m := by
  refine ⟨min B.cutoff (Hydro.cap (Label m)),lt_min B.positive (Hydro.cap_pos _),?_⟩
  intro U d μ t α hu
  obtain ⟨D⟩ := Seven.couplings hu
  let l : Levels := ⟨U,d,μ,t,α,hu,D⟩
  refine ⟨l,rfl,rfl,rfl,rfl,rfl,?_⟩
  intro g hg ht β
  obtain ⟨ht,ht'⟩ := le_min_iff.mp ht
  exact at_zero B hc hr hN hd l hg ht ht'

end Tide
end Track
end Mol

namespace Molecule
open Mol.Track Filter Topology Coarse.Choices

theorem canonical_bkt :
    ∀ᶠ c : ℝ in atTop, ∀ᶠ r : ℕ in atTop, ∀ᶠ m : ℕ in atTop,
      Mol.Track.Tide.Certified c r m := by
  filter_upwards [eventually_ge_atTop (mega^2)] with c hc
  obtain ⟨N,hN⟩ := eventually_atTop.mp (Cable.lengths (capacity_big hc))
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop 2] with r hr h₂
  filter_upwards [provisions hc r,Tide.thick c r] with m hm ht
  obtain ⟨B⟩ := hm
  exact Tide.certified B hc h₂ (hN _ (hr.trans (Nat.le_succ _))) ht

end Molecule
end Plaquette
