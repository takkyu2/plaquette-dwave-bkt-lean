module

public import Plaquette.MolRingLift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! Quantify the molecular equation of state before choosing its microscopic data. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Result
open Filter Topology
set_option synthInstance.maxSize 4096

open Mol.Track Molecule Mol.Cellar Mol.Cellar.Wire
open scoped Seven
variable {r m : ℕ} {c : ℝ} {P : Tuning} {B : Provision c r m} {σ : ℝ}
open Coarse.Choices
open Track (Label)

theorem molecular_width : MolecularEquivalence := by
  unfold MolecularEquivalence
  filter_upwards [eventually_ge_atTop (mega^2)] with c hc
  obtain ⟨N,hN⟩ := eventually_atTop.mp (Cable.lengths (capacity_big hc))
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop 2] with r hr h₂
  have hfit := hN _ (hr.trans (Nat.le_succ _))
  filter_upwards [provisions hc r,Tide.thick c r] with m hm hd
  obtain ⟨B⟩ := hm
  have hc' := (sq_pos_of_pos (Big.pos
    (show Big mega from le_rfl))).trans_le hc
  refine ⟨hc',min B.cutoff (Hydro.cap (Label m)),lt_min B.positive (Hydro.cap_pos _),?_⟩
  intro U d μ t α hu
  obtain ⟨D⟩ := Seven.couplings hu
  let l : Mol.Levels := ⟨U,d,μ,t,α,hu,D⟩
  let z := Mol.rates l
  refine ⟨z.J,z.v,z.scale.1,z.scale.2,z.length.1,z.length.2,?_⟩
  intro g β hg ht hβ hb hb'
  obtain ⟨ht,hcap⟩ := le_min_iff.mp ht
  obtain ⟨w,s,hs⟩ := Crown.Twins.ranges (Mol.rates l) hb hb' (γ:=0) (by norm_num)
  let P : Tuning := ⟨l,l.U,l.d,0,coupling c r m,β,g,s,B.p,maximumX c r⟩
  have hv : Regular P (Label m) (Copy m) B.δ B.R₀ w :=
    B.prepared.regular ⟨rfl,rfl⟩ hs (B.unit.trans (by norm_num))
      ((count_unit hc'.le r m).le.trans (intensity_le hc r)) hg.le
      (le_min_iff.mp ht).1 hβ.le hb hb'
  have hw : Window P B w := ⟨hc,h₂,hfit,rfl,ht,hβ,rfl,rfl,hv⟩
  have hcan := Tide.at_zero B hc h₂ hfit hd l hg ht hcap hβ hb hb'
  have hC : 1344000 ≤ c := by linarith [hw.great]
  apply reservoir_molecule hw hcap hd
  intro ρ hρ hρ' j hj
  exact (molecule_fixed hC hβ hρ hρ' hj hcan).2

end Result
end Plaquette
