module

public import Plaquette.MolWakeResult
public import Plaquette.MolRingAligned
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! Low and high positive temperature in the molecular model at fixed particle number. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Result
open Filter Topology
set_option synthInstance.maxSize 4096

def MolecularCanonical :=
  ∀ᶠ c : ℝ in atTop, ∀ᶠ r : ℕ in atTop, ∀ᶠ m : ℕ in atTop,
    0 < c ∧ ∃ g₀ b : ℝ, 0 < g₀ ∧ 0 < b ∧ b < 1 ∧
    ∀ U d μ t α g : ℝ, Seven.Region U d μ t α → 0 < g → g ≤ g₀ →
    ∀ ρ : ℝ, 0.90 ≤ ρ → ρ ≤ 1.10 → ∀ j : ℕ → ℕ, Tendsto (loading7 r m j) atTop (𝓝 ρ) →
      Phases (Molecule.model r m U d μ t α g c 0) (Molecule.corner r)
        (fun n => some (j n)) g c (1/520) b

open Mol.Track Coarse.Choices Mol.Cellar Mol.Cellar.Wire
open Track (Label)
open scoped Seven

theorem molecular_fixed_phases : MolecularCanonical := by
  unfold MolecularCanonical
  filter_upwards [eventually_ge_atTop (mega^2),eventually_ge_atTop 1344000] with c hc hC
  obtain ⟨N,hN⟩ := eventually_atTop.mp (Cable.lengths (capacity_big hc))
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop 2] with r hr h₂
  have hfit := hN _ (hr.trans (Nat.le_succ _))
  filter_upwards [provisions hc r,Tide.thick c r] with m hm hd
  obtain ⟨B⟩ := hm
  have hc' := (sq_pos_of_pos (Big.pos (show Big mega from le_rfl))).trans_le hc
  refine ⟨hc',min B.cutoff (Hydro.cap (Label m)),Mol.Seam.hotScale r m,
    lt_min B.positive (Hydro.cap_pos _),Mol.Seam.hot_pos ..,Mol.Seam.hot_small ..,?_⟩
  intro U d μ t α g hu hg ht ρ hρ hρ' j hj β hβ
  obtain ⟨D⟩ := Seven.couplings hu
  let l : Mol.Levels := ⟨U,d,μ,t,α,hu,D⟩
  obtain ⟨ht,hcap⟩ := le_min_iff.mp ht
  constructor
  · intro hb hb'
    have hcan := Tide.at_zero B hc h₂ hfit hd l hg ht hcap hβ hb hb'
    have hu' := molecule_fixed hC hβ hρ hρ' hj hcan
    exact hu'
  intro hb
  have hv' := Tide.scaled_hot B h₂ l hg ht hβ hb ρ hρ hρ' j hj
  refine normal_of hv'.1 hv'.2 ?_
  have he := Tide.band (r:=r) (m:=m) (j:=j) hρ hρ' hj
  filter_upwards [B.canonical_flat h₂ l hg ht hβ hb,he] with n hn hx
  exact hn _ hx


end Result
end Plaquette
