module

public import Plaquette.CrownMag
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The full spin set provides all hypotheses of the magnetic ladder estimate. -/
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

variable (J)
theorem count_sum (x : ℝ) :
    ∑ a, Real.exp (x * pole (Fintype.card J) (count J a)) =
      Real.exp (Fintype.card J * Real.log (mass x)) := by
  rw [Real.exp_nat_mul,Real.exp_log (mass_pos _)]
  have he : mass x = ∑ j : Bool, Real.exp (x*poleBit j) := by
    rw [mass,Fintype.sum_bool,add_comm]
    simp [poleBit];ring_nf
  rw [he,← card_univ (α:=J),← prod_const]
  rw [Fintype.prod_sum (κ:=fun _ : J => Bool) (fun _ b => Real.exp (x*poleBit b)),card_univ]
  exact sum_congr rfl fun a _ => by rw [← height_value,Finset.mul_sum,Real.exp_sum]

theorem count_cap (k : ℕ) (x : ℝ) :
    (stepW J k).trace * Real.exp (x * pole (Fintype.card J) k) ≤
      Real.exp (Fintype.card J * Real.log (mass x)) := by
  rw [← count_sum J,step_trace,← nsmul_eq_mul,← sum_const]
  let S := univ.filter fun a => count J a = k
  refine le_trans (b:=∑ a ∈ S, Real.exp (x * pole (Fintype.card J) (count J a))) ?_
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => (Real.exp_pos _).le))
  exact le_of_eq (sum_congr rfl fun _ h => by rw [(mem_filter.mp h).2])

theorem levels : Levels (Fintype.card J) (stepW J) (high J) (low J) (lengthSq J) where
  part := step_total J
  top := step_top J
  nonneg k := by rw [step_trace];positivity
  transport := transport J
  lower k := by
    rw [lengthSq,mul_add,mul_add,← Matrix.mul_assoc,← Matrix.mul_assoc,
      step_axis,Matrix.smul_mul,step_axis,smul_smul,← add_smul]
    congr 2;ring
  upper k := by
    rw [length_alt,mul_add,mul_sub,← Matrix.mul_assoc,← Matrix.mul_assoc,
      step_axis,Matrix.smul_mul,step_axis,smul_smul,← sub_smul]
    have hp : pole (Fintype.card J) (k+1) = pole (Fintype.card J) k + 1 := by
      unfold pole;push_cast;ring
    rw [hp]
    congr 2;ring
  commute := length_comm J
  count := count_cap J

theorem radial_upper [Nonempty J] (h : Saddle t w) :
    let m : ℝ := Fintype.card J
    (exp (zone m t w (lengthSq J))).trace ≤ (m+1)^2 * Real.exp (m * gain t w + (t+1)) :=
  (levels J).total Fintype.card_pos h

end Crown
end Plaquette
