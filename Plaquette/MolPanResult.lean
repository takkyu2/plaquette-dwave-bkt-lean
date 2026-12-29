module

public import Plaquette.MolPanModel
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Fixed positive-temperature algebraic order and positive equilibrium free-energy curvature in the subdivided seven-site molecular array. -/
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

open Matrix Tensor Crown
set_option synthInstance.maxSize 4096
variable (P : Tuning) {g C U d μ : ℝ} {i₀ j₀ : Copy m}



variable {δ R₀ σ ε X₀ a₀ : ℝ} {P : Tuning}
  (hP : Regular P (Plaquette.Track.Label m) (Copy m) δ R₀ σ)
  (F : Point n r → ℕ → Copy m)

open Filter Topology Coarse.Choices Seed.Coat Veil
variable {c γ β l₀ : ℝ} {l : Levels}


def Statement (c : ℝ) (r m : ℕ) :=
  0 < c ∧ 0 < faster c ∧ faster c < 1/4 ∧ ∃ g₀ : ℝ, 0 < g₀ ∧
    ∀ U d μ t α : ℝ, Seven.Region U d μ t α →
    ∃ l : Levels, l.U = U ∧ l.d = d ∧ l.μ = μ ∧ l.t = t ∧ l.α = α ∧
      11 ≤ limitV l ∧ ∀ ν g : ℝ, |ν| ≤ limitV l → 0 < g → g ≤ g₀ →
      ∀ β : ℝ, 0 < β → 1 ≤ β*g^2 → β*g^2 ≤ 2 → Detailed c r m l ν g β

theorem Provision.statement (B : Provision c r m) (hc : mega^2 ≤ c) (hr : 2 ≤ r)
    (hN : Cable.ChainFits (capacity c) (r+1)) : Statement c r m := by
  have hp := (sq_pos_of_pos (Big.pos (show Big mega from le_rfl))).trans_le hc
  refine ⟨hp,(faster_range hc).1,(faster_range hc).2,B.cutoff,B.positive,?_⟩
  intro U d μ t α hu
  obtain ⟨D⟩ := Seven.couplings hu
  let l : Levels := ⟨U,d,μ,t,α,hu,D⟩
  refine ⟨l,rfl,rfl,rfl,rfl,rfl,limitV_min l,?_⟩
  exact fun _ _ hν hg ht _ => B.cold hc hr hN l hν hg ht

end Track
end Mol

namespace Molecule
open Mol.Track Filter Topology Coarse.Choices

/-- All sufficiently large real C, then all sufficiently large N=r+1,
then all sufficiently large even M=2(m+1). The positive coupling threshold
is uniform in the full five-parameter box and both thermal endpoints. -/
theorem quantitative_bkt :
    ∀ᶠ c : ℝ in atTop, ∀ᶠ r : ℕ in atTop, ∀ᶠ m : ℕ in atTop,
      Mol.Track.Statement c r m := by
  filter_upwards [eventually_ge_atTop (mega^2)] with c hc
  obtain ⟨N,hN⟩ := eventually_atTop.mp (Cable.lengths (capacity_big hc))
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop 2] with r hr h₂
  filter_upwards [provisions hc r] with m hm
  obtain ⟨B⟩ := hm
  exact B.statement hc h₂ (hN _ (hr.trans (Nat.le_succ _)))

end Molecule
end Plaquette
