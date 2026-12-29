module

public import Plaquette.PetalCore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.FinCases

/-! Pair opposite species under the signed internal quarter turn and mirror. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Iris
open Matrix
set_option synthInstance.maxSize 4096
variable {n r m q : ℕ}

namespace Solid
variable {d N : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

namespace Twin
open Spec.Dimer
open Spec.Crystal (Grid)
open scoped Plaquette.Seven
variable (b : Bool) (u : Index n d) (x : Grid n d)

section
variable {W : Type} [AddCommGroup W] [Module ℝ W]

def inner (T : Fin 7 → Fin 7 → W) (N : Fin 7 → W) (a : Bool) (D μ t α : ℝ) :=
  let arms := (T 0 4 + T 1 4) + (T 2 5 + T 3 5)
  let hub := (T 0 6 + T 1 6) + (T 2 6 + T 3 6)
  arms + t • hub + (if a then (-1:ℝ) else 1) • (D • (T 0 1-T 2 3) +
    μ • ((N 0+N 1)-(N 2+N 3)) + α • (N 4-N 5))

theorem rotated (T : Fin 7 → Fin 7 → W) (N : Fin 7 → W)
    (hs : ∀ i j, T i j = T j i) (a : Bool) (D μ t α : ℝ) :
    inner (fun i j => T (sites b i) (sites b j)) (N ∘ sites b) a D μ t α =
      inner T N (!a) D μ t α := by
  have he : sites b 0 = 2 ∧ sites b 1 = 3 ∧ sites b 2 = (if b then 1 else 0) ∧
      sites b 3 = (if b then 0 else 1) ∧ sites b 4 = 5 ∧ sites b 5 = 4 ∧ sites b 6 = 6 := by
    revert b;decide
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆⟩ := he
  simp only [inner,Function.comp_apply,h₀,h₁,h₂,h₃,h₄,h₅,h₆]
  cases b <;> cases a <;>
    simp only [Bool.not_false,Bool.not_true,Bool.false_eq_true,ite_false,ite_true,hs 1 0] <;> module

end

theorem core_at (U D μ t α : ℝ) :
    moveBy (across b n d) (core U D μ t α u) = core U D μ t α (other n d u) := by
  simp only [core,map_add,map_sub,map_smul,local_at,line_at,count_at]
  have he := rotated b (line (other n d u)) (countAt (other n d u))
    (backwards _) u.2 D μ t α
  exact congrArg (fun v => (U/2) • Spec.Dimer.onsite (other n d u) + Spec.Crystal.paint u.1 • v) he

end Twin
end Solid
end Iris
end Plaquette
