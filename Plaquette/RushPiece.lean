module

public import Plaquette.RushKit
public import Plaquette.RushCap
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! An insertion with the difference of charge phases in the numerator. Its norm is regular even at zero angle. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Charge
open Matrix NormedSpace Filter Topology
open scoped Matrix.Norms.L2Operator ComplexConjugate
variable {ι κ J : Type} [Fintype κ] [DecidableEq κ]
  {A B C D X Y W H : CM κ} {K R a b t u v : ℝ} {s : Bool} {z : ℂ}

variable [Fintype ι] {E A₀ B₀ : ι × Bool → CM κ} {C₀ : ι → CM κ}

def term (z : ℂ) (A B C : CM κ) := z • (A*C-C*B)

theorem Modest.product (hx : Modest E R X) (hy : Modest E R Y) :
    ‖X*Y‖ ≤ R^2 ∧ variation E false (X*Y) ≤ 2*R^2 := by
  have hr := (norm_nonneg _).trans hx.1
  refine ⟨(norm_mul_le ..).trans ((mul_le_mul hx.1 hy.1 (norm_nonneg _) hr).trans_eq (sq _).symm),
    (var_mul E true true X Y).trans ?_⟩
  exact (add_le_add (mul_le_mul hx.2 hy.1 (norm_nonneg _) hr)
      (mul_le_mul hx.1 hy.2 (var_nn ..) hr)).trans_eq (by ring)

theorem term_cost (ha : Modest E R A) (hb : Modest E R B) (hc : Modest E R C) (hz : ‖z‖ ≤ 2) :
    ‖term z A B C‖ ≤ 4*R^2 ∧ variation E false (term z A B C) ≤ 8*R^2 := by
  obtain ⟨hf,hu⟩ := ha.product hc
  obtain ⟨hg,hv⟩ := hc.product hb
  rw [term,norm_smul,var_scale]
  constructor
  · refine (mul_le_mul hz ((norm_sub_le ..).trans (add_le_add hf hg))
      (norm_nonneg _) (by norm_num)).trans_eq (by ring)
  exact (mul_le_mul hz ((var_sub ..).trans (add_le_add hu hv))
    (var_nn ..) (by norm_num)).trans_eq (by ring)

end Charge
end Plaquette
