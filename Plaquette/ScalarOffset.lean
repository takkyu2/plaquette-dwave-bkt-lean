module

public import Plaquette.BankPot
public import Plaquette.Square
import Mathlib.Tactic.Ring

/-! Prove the common chemical shift before substituting the spectral formula for either endpoint. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Square

theorem offset_model (r m q : ℕ) (U d g lam μ ν : ℝ) :
    Bank.Offset (model r m q U d g lam μ) (model r m q U d g lam ν) (ν-μ) := by
  refine ⟨rfl,rfl,rfl,fun i => ?_⟩
  simp only [model]
  ring

end Square
end Plaquette
