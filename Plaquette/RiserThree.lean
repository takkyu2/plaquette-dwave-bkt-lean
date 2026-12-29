module

public import Plaquette.RiserSquare
public import Plaquette.RiserWeight
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! For sufficiently large volumes a sector cannot be an isolated parity spike. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Charge
open Matrix NormedSpace Filter Topology
open scoped Matrix.Norms.L2Operator ComplexConjugate
variable {ι κ J : Type} [Fintype κ] [DecidableEq κ]
  {A B C D X Y W H : CM κ} {K R a b t u v : ℝ} {s : Bool} {z : ℂ}

namespace Ladder
variable {P Q U : CM κ} [Fintype ι] {E : ι × Bool → CM κ}

variable [Nonempty ι] [Nonempty κ] (h : Fast H E K)
  (hp : Gate H P) (hq : Gate H Q) (hu : Gate H U)
  (hc : ∀ i, E (i,s)*P = Q*E (i,s)) (hd : ∀ i, E (i,s)*Q = U*E (i,s))

include h hp hq hu hc hd in
theorem three (ha : count ι/4 ≤ a) (he : Q * (∑ i, E (i,s) * (E (i,s))ᴴ) = (a:ℂ) • Q)
    (hn : 2 * ceiling K ^ 3 ≤ count ι) :
    mass H Q ^ 2 ≤ 64 * mass H P * (mass H U + mass H Q) := by
  have hm : 0 ≤ mass H Q := norm_nonneg _
  have hn' := count_pos ι
  have h₁ := (pow_le_pow_left₀ (mul_nonneg (by positivity) hm)
    (lower h hp hq hc ha he) 2).trans (hp.cs h.herm _)
  have h₂ := (repeated h hp hq hu hc hd).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hn hn'.le) hm))
  have h₃ := h₁.trans (mul_le_mul_of_nonneg_left h₂ (norm_nonneg _))
  apply le_of_mul_le_mul_left _ (pow_pos hn' 2)
  linarith only [h₃]

end Ladder
end Charge
end Plaquette
