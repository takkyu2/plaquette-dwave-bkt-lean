module

public import Plaquette.MolHeatBreak
public import Plaquette.MolPanResult
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Uniform high-temperature exponential decay and vanishing stiffness for the identical Hamiltonian. -/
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


def Normal (c : ℝ) (r m : ℕ) (l : Levels) (ν g β : ℝ) :=
  let G := Molecule.model r m l.U l.d l.μ l.t l.α g c ν
  (∀ (n : ℕ) (x y : Site n),
    (∀ i j, |corr G none β (corner r i) (corner r j) x y| ≤ 96 * (1/2 : ℝ)^R (y-x)) ∧
    |avgCorr G (corner r) none β x y| ≤ 96 * (1/2 : ℝ)^R (y-x)) ∧
  (∀ (n : ℕ) (i : Bool), |stiffness G n none β i| ≤ residual β n) ∧
  (∀ i, Tendsto (fun n => stiffness G n none β i) atTop (𝓝 0))

theorem Provision.hot (B : Provision c r m) (hr : 2 ≤ r)
    (l : Levels) {ν : ℝ} (hν : |ν| ≤ limitV l)
    (hg : 0 < g) (ht : g ≤ B.cutoff) (hβ : 0 < β)
    (hb : β*g^2 ≤ Seam.hotScale r m) : Normal c r m l ν g β := by
  obtain ⟨γ,hγ,rfl⟩ := bias_real hν
  let P : Tuning := ⟨l,l.U,l.d,γ,coupling c r m,β,g,0,B.p,maximumX c r⟩
  have hv : Seam.Cheap P r m c :=
    ⟨⟨rfl,rfl⟩,hr,wired rfl,B.unit.trans (by norm_num),hγ.trans (by norm_num),hg.le,
      (le_min_iff.mp (le_min_iff.mp ht).2).1⟩
  let G := hub P r m c
  have hh := hv.hot hβ.le hb
  have hd (n : ℕ) := stiffness_of_control G (Seam.grand n r m) hβ (hh n)
  refine ⟨?_,hd,?_⟩
  · intro n x y
    have he := exponential_of_control G (Seam.grand n r m) (hh n)
    exact ⟨fun i j => he _ _ x y,average_bound G _ _ _ x y fun i j => he _ _ x y⟩
  intro i
  rw [tendsto_zero_iff_abs_tendsto_zero]
  exact squeeze_zero (fun _ => abs_nonneg _) (fun n => hd n i) (residual_zero _)

def Both (c : ℝ) (r m : ℕ) :=
  0 < c ∧ 0 < faster c ∧ faster c < 1/4 ∧ ∃ g₀ b₀ : ℝ, 0 < g₀ ∧ 0 < b₀ ∧ b₀ < 1 ∧
    ∀ U d μ t α : ℝ, Seven.Region U d μ t α →
    ∃ l : Levels, l.U = U ∧ l.d = d ∧ l.μ = μ ∧ l.t = t ∧ l.α = α ∧
      11 ≤ limitV l ∧ ∀ ν g : ℝ, |ν| ≤ limitV l → 0 < g → g ≤ g₀ →
      ∀ β : ℝ, 0 < β → (1 ≤ β*g^2 → β*g^2 ≤ 2 → Detailed c r m l ν g β) ∧
        (β*g^2 ≤ b₀ → Normal c r m l ν g β)

theorem Provision.both (B : Provision c r m) (hc : mega^2 ≤ c) (hr : 2 ≤ r)
    (hN : Cable.ChainFits (capacity c) (r+1)) : Both c r m := by
  have hp := (sq_pos_of_pos (Big.pos (show Big mega from le_rfl))).trans_le hc
  refine ⟨hp,(faster_range hc).1,(faster_range hc).2,B.cutoff,Seam.hotScale r m,
    B.positive,Seam.hot_pos r m,Seam.hot_small r m,?_⟩
  intro U d μ t α hu
  obtain ⟨D⟩ := Seven.couplings hu
  let l : Levels := ⟨U,d,μ,t,α,hu,D⟩
  refine ⟨l,rfl,rfl,rfl,rfl,rfl,limitV_min l,?_⟩
  exact fun _ _ hν hg ht _ hβ =>
    ⟨B.cold hc hr hN l hν hg ht hβ,B.hot hr l hν hg ht hβ⟩

end Track
end Mol

namespace Molecule
open Mol.Track Filter Topology Coarse.Choices

theorem molecular_phases :
    ∀ᶠ c : ℝ in atTop, ∀ᶠ r : ℕ in atTop, ∀ᶠ m : ℕ in atTop,
      Mol.Track.Both c r m := by
  filter_upwards [eventually_ge_atTop (mega^2)] with c hc
  obtain ⟨N,hN⟩ := eventually_atTop.mp (Cable.lengths (capacity_big hc))
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop 2] with r hr h₂
  filter_upwards [provisions hc r] with m hm
  obtain ⟨B⟩ := hm
  exact B.both hc h₂ (hN _ (hr.trans (Nat.le_succ _)))

end Molecule
end Plaquette
