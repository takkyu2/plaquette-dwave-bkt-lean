module

public import Plaquette.Physical
public import Plaquette.FlintResult
public import Plaquette.CanonicalReport
public import Plaquette.GrandReport
public import Plaquette.MolecularReport

/-! Relating the independent Fock-space specification to the microscopic temperature and phase statements. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Result
open Filter Topology
set_option synthInstance.maxSize 4096

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

theorem plane_response : Spec.Result.Equilibrium := by
  intro P I E _ _ _ _ G n k hk β hβ i
  let A : Cell P I E := ⟨G.U,G.potential,G.inner,G.outer⟩
  exact exact_response A n k hk β hβ i

theorem plane_finite : Spec.Result.FinitePlane := by
  intro P I E _ _ _ _ G m v j hv β hb
  let A : Cell P I E := ⟨G.U,G.potential,G.inner,G.outer⟩
  exact PairScale.finite_temperature A v j hv hb

theorem plane_canonical : Spec.Result.Canonical := fixed_electrons
theorem plain_square : Spec.Result.Bipartite := Flint.bipartite
theorem plane_grand : Spec.Result.Grand := variable_electrons

theorem single_region {U d μ t α : ℝ} (h : Spec.Seven.Region U d μ t α) :
    Seven.Region U d μ t α := ⟨h.rep,h.dia,h.pot,h.endpt,h.aux⟩

theorem plane_molecular : Spec.Result.Molecular := by
  unfold Spec.Result.Molecular
  have he := molecular_electrons
  unfold Molecular at he
  filter_upwards [he] with c hc
  filter_upwards [hc] with r hr
  filter_upwards [hr] with m hm
  obtain ⟨hp,g,b,hg,hb,hb',h⟩ := hm
  exact ⟨hp,g,b,hg,hb,hb',fun U d μ t α hh => h U d μ t α (single_region hh)⟩

end Result
end Plaquette
