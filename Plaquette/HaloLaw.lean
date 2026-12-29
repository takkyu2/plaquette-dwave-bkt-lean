module

public import Plaquette.VaneLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! Uniform asymptotic amplitude along a whole closed interval of fields. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Result
open Filter Topology
set_option synthInstance.maxSize 4096

def Envelope {P I E : Type} [Fintype P] [DecidableEq P] [Fintype I] [Fintype E] {m : ℕ}
    (G : ℝ → Cell P I E) (v : Copy m → Fin 4 → P) (β : ℝ) (K : ℝ → ℝ) (S : Set ℝ) :=
  ∃ (A : ℝ → ℝ) (W : ℝ → SpinWave.Kernel (Option (Copy m × Copy m))), ContinuousOn A S ∧
    (∀ s ∈ S, 0 < A s ∧ SpinWave.Local (values (G s) v (fun _ => none) β) id (W s)) ∧
    ∀ x y : ℕ → SpinWave.Point, Tendsto (fun n => SpinWave.radius (x n) (y n)) atTop atTop →
      ∀ i, TendstoUniformlyOn (fun n s =>
        SpinWave.euclid (x n) (y n) ^ SpinWave.eta (K s) * W s i (x n) (y n)) A atTop S

end Result
end Plaquette
