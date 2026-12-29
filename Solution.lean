module

public import Plaquette.PlaneBridge
public import Plaquette.CrystalBridge
public import Plaquette.DimerBridge
public import Plaquette.IrisBridge
public import Plaquette.RingBridge
public import Plaquette.PetalLaw
public import Plaquette.MolRingBridge
public import Plaquette.AshReport
public import Plaquette.UniformReport

/-! Theorems compared against the independent physical specification. -/
@[expose] public section
namespace Plaquette.Result

theorem d_wave : Spec.Result.DWave := character_report
theorem equilibrium : Spec.Result.Equilibrium := plane_response
theorem canonical_bkt : Spec.Result.Canonical := plane_canonical
theorem grand_bkt : Spec.Result.Grand := plane_grand
theorem molecular_bkt : Spec.Result.Molecular := plane_molecular
theorem cubic_order : Spec.Result.Cubic := cube_report
theorem planar_order : Spec.Result.Planar := sheet_report
theorem finite_crystal : Spec.Result.FiniteCrystal := box_report
theorem condensation : Spec.Result.Condensation := Mol.Dimer.Direct.condensation
theorem long_range : Spec.Result.LongRange := Mol.Dimer.Direct.long_range
theorem rigidity : Spec.Result.Rigidity := Mol.Dimer.Direct.rigidity
theorem chemical_equivalence : Spec.Result.Equivalence := equivalence_report
theorem crystal_wave : Spec.Result.CrystalWave := lattice_points
theorem molecular_canonical : Spec.Result.MolecularCanonical := molecular_fixed_report
theorem molecular_equivalence : Spec.Result.MolecularEquivalence := molecular_equivalence_report
theorem finite_plane : Spec.Result.FinitePlane := plane_finite
theorem ground_state : Spec.Result.GroundState := Ash.physical_ground
theorem d_wave_modes : Spec.Result.DWaveModes := Ash.modes
theorem bipartite_bkt : Spec.Result.Bipartite := plain_square
theorem ground_curvature : Spec.Result.GroundCurvature := Willow.electronic
theorem square_rigidity : Spec.Result.SquareRigidity := Willow.square_uniform
theorem molecular_rigidity : Spec.Result.MolecularRigidity := Willow.molecular_uniform

end Plaquette.Result
