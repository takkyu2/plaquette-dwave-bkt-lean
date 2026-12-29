module

public import Plaquette.BankPot
public import Plaquette.MolVeilRatio
import Mathlib.Tactic.Ring

/-! Prove the common chemical shift before substituting the spectral formula for either endpoint. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Molecule
open Tensor Harmonic

theorem offset_model (r m : ℕ) (c U d p t α g μ ν : ℝ) :
    Bank.Offset (model r m U d p t α g c μ) (model r m U d p t α g c ν) ((ν-μ)*g^2) := by
  refine ⟨rfl,rfl,rfl,fun i => ?_⟩
  simp only [model]
  ring

theorem piece_cut (β : ℝ) {n r m : ℕ} (G : Cell (Orb r m) (Inside r m) (Channel m))
    (X : Sq (Mol.Seam.RealIndex n r m)) (w : Winding) :
    Bank.piece G none β X true w = Mol.Seam.cutRecord G n β X w := by
  unfold Bank.piece Mol.Seam.cutRecord
  refine tsum_congr fun u => ?_
  by_cases h : Veil.Clear (Veil.stains u.val) <;>
    simp [Bank.selectCoeff,Bank.keep,Mol.Seam.cutCoeff,h]

end Molecule
end Plaquette
