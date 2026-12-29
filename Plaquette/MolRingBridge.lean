module

public import Plaquette.PlaneBridge
public import Plaquette.MolRingReport
public import Plaquette.MolSillReport

/-! Match the equation of state and the two equilibrium ensembles on the physical Fock spaces. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Result
open Filter Topology
set_option synthInstance.maxSize 4096

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

theorem molecular_equivalence_report : Spec.Result.MolecularEquivalence := by
  unfold Spec.Result.MolecularEquivalence
  have he := molecular_width
  unfold MolecularEquivalence at he
  filter_upwards [he] with c hc
  filter_upwards [hc] with r hr
  filter_upwards [hr] with m hm
  obtain ⟨hp,g,hg,h⟩ := hm
  exact ⟨hp,g,hg,fun U d μ t α hh => h U d μ t α (single_region hh)⟩

theorem molecular_fixed_report : Spec.Result.MolecularCanonical := by
  unfold Spec.Result.MolecularCanonical
  have he := molecular_fixed_phases
  unfold MolecularCanonical at he
  filter_upwards [he] with c hc
  filter_upwards [hc] with r hr
  filter_upwards [hr] with m hm
  obtain ⟨hp,g,b,hg,hb,hb',h⟩ := hm
  exact ⟨hp,g,b,hg,hb,hb',fun U d μ t α g' hh => h U d μ t α g' (single_region hh)⟩


end Result
end Plaquette
