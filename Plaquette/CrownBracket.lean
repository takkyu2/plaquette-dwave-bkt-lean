module

public import Plaquette.CrownNorm
public import Plaquette.Brackets
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! An exact commutator identity with one inverse group size at each step. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Crown
open Filter Topology
variable {t w v u x y r q n γ : ℝ}

open Matrix NormedSpace Tensor
open scoped Matrix.Norms.L2Operator
variable {κ : Type} [Fintype κ] [DecidableEq κ]
  {A C R S Z P Q X Y : Sq κ} {f : Sq κ →ₗ[ℝ] ℝ}

variable {J : Type} [Fintype J] [DecidableEq J] {i j : J}

open Plaquette.Lattice
variable {μ : Sq κ →ₗ[ℝ] ℝ} {a b c d ε : ℝ}

variable (J) [Nonempty J]

theorem norm_mean (X : Sq Bool) : ‖mean J X‖ ≤ ‖X‖ := by
  have hp := pop_pos J
  rw [mean,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
  have hb : ‖total J X‖ ≤ pop J * ‖X‖ := sum_norm fun i =>
    embedded_norm (atLeaf i) (atLeaf_tr i) _
  exact (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ (pop J)⁻¹)).trans_eq
    (inv_mul_cancel_left₀ hp.ne' _)

theorem norm_group (b : Bool) (X : Sq Bool) : ‖group J b X‖ ≤ ‖X‖ :=
  (embedded_norm (wing b) (wing_tr b) _).trans (norm_mean J X)

def spinLie (n : ℝ) (A B : Sq κ) := n • lie A B

omit [Nonempty J] in
theorem mean_lie (A B : Sq Bool) :
    lie (mean J A) (mean J B) = (pop J)⁻¹ • mean J (lie A B) := by
  rw [mean,mean,lie_scale,lie_smul,lie,total_lie,mean,lie]

theorem group_lie (a b : Bool) (A B : Sq Bool) :
    spinLie (pop J) (group J a A) (group J b B) =
      if a=b then group J a (lie A B) else 0 := by
  by_cases h : a=b
  · subst b
    rw [ite_eq_left rfl,group,group,spinLie,lie,← map_mul,← map_mul,← map_sub]
    change pop J • wing a (lie (mean J A) (mean J B)) = _
    rw [mean_lie,map_smul,smul_smul,mul_inv_cancel₀ (pop_pos J).ne',one_smul];rfl
  have hh : Commute (group J a A) (group J b B) := by
    cases a <;> cases b
    · exact (h rfl).elim
    · exact wing_comm ..
    · exact (wing_comm ..).symm
    exact (h rfl).elim
  rw [ite_eq_right h,spinLie,lie_eq_zero hh,smul_zero]

omit [DecidableEq J] [DecidableEq κ] in
theorem undo_spin (A B : Sq κ) :
    lie A B = (pop J)⁻¹ • spinLie (pop J) A B := by
  rw [spinLie,smul_smul,inv_mul_cancel₀ (pop_pos J).ne',one_smul]

theorem norm_comm (a b : Bool) (A B : Sq Bool) :
    ‖spinLie (pop J) (group J a A) (group J b B)‖ ≤ 2*‖A‖*‖B‖ := by
  rw [group_lie]
  split
  · exact (norm_group ..).trans (lie_norm A B)
  rw [norm_zero];positivity

end Crown
end Plaquette
