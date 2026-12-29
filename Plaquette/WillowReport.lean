module

public import Plaquette.WillowCrystal
public import Plaquette.WillowDimer
public import Plaquette.DimerBridge

/-! Strict curvature of the spectral minimum in the two explicit electronic models. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Willow
open Crystal Mol.Dimer
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

theorem twist_direct {n d : ℕ} (H : Op (Sites n d)) (a : Fin n) (b : Crystal.Cycle d)
    (g ξ ζ : ℝ) : Spec.Dimer.twisted H a b g ξ ζ = twisted H a b g ξ ζ := by
  funext θ
  simp only [twisted,arrival,Direct.direct_forward]
  rfl

theorem electronic : Spec.Result.GroundCurvature := by
  constructor
  · intro n d M hM he δ g hg a b
    let _ : NeZero M := ⟨hM.ne'⟩
    exact square_curved (M:=M) a b he δ hg
  intro n U D μ t α r ξ ζ hp d hd he g hg a b
  rw [twist_direct,Direct.direct_h]
  exact Fold.dimer_curved a b (Direct.genuine hp) hg hd he

end Willow
end Plaquette
