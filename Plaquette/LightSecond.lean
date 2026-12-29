module

public import Plaquette.LightGrid
public import Plaquette.LightTrace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Bipartite symmetry and the second moment of the periodic walk. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Crystal
namespace Light
open Filter Topology Real

open scoped ComplexConjugate
set_option synthInstance.maxSize 4096
variable {n d : ℕ}

theorem speed_neg (p : ℝ → ℝ) :
    ∑ k : Grid n d, p (-speed k) = ∑ k : Grid n d, p (speed k) := by
  apply Fintype.sum_equiv (Equiv.addRight (fun _ => half d))
  intro k
  simp [speed,C_half,neg_div]

theorem speed_bound (k : Grid n d) : |speed k| ≤ 1 := by
  rw [speed,abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) n)]
  apply div_le_one_of_le₀ _ (Nat.cast_nonneg _)
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => abs_C (k i)).trans ?_)
  simp

theorem speed_scalar (hd : 0 < d) (a b : Fin n) :
    ∑ k : Grid n d, C (k a) * C (k b) =
      if a = b then (Fintype.card (Grid n d):ℝ)/2 else 0 := by
  have hz (x : Grid n d) : ∑ k, C (phase k x) =
      if x = 0 then (Fintype.card (Grid n d):ℝ) else 0 := by
    simp only [phase_symm _ x,sum_C]
  have he : previous b (step a (0:Grid n d)) = 0 ↔ a = b := by
    constructor
    · intro h
      exact axis_injective (0:Grid n d) (by simpa only [step_previous] using congrArg (step b) h)
    rintro rfl
    exact previous_step _ _
  have h1 := hz (step b (step a 0))
  have h2 := hz (previous b (step a 0))
  simp only [phase_step,phase_zero,zero_add,C_add,ite_eq_right (no_two hd a b _),
    sum_sub_distrib] at h1
  simp only [phase_back,phase_step,phase_zero,zero_add,C_sub,he,sum_add_distrib] at h2
  split_ifs at * <;> linarith only [h1,h2]

variable [NeZero n]

theorem speed_sum (k : Grid n d) : (∑ i, C (k i)) = (n:ℝ)*speed k := by
  rw [speed,mul_div_cancel₀ _ (by exact_mod_cast (NeZero.ne n))]

@[simp] theorem speed_origin : speed (0:Grid n d) = 1 := by
  have h : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  simp [speed,h]

theorem speed_one {k : Grid n d} : speed k = 1 ↔ k = 0 := by
  constructor
  · intro h
    have hs : (∑ i, (1-C (k i))) = 0 := by
      rw [sum_sub_distrib,speed_sum,h];simp
    exact funext fun i => C_eq_one.mp (sub_eq_zero.mp
      ((sum_eq_zero_iff_of_nonneg (fun j _ => sub_nonneg.mpr (abs_le.mp (abs_C (k j))).2)).mp
        hs i (mem_univ _))).symm
  rintro rfl;exact speed_origin

theorem speed_second (hd : 0 < d) (hn : n ≤ 3) :
    (Fintype.card (Grid n d):ℝ)/6 ≤ ∑ k : Grid n d, speed k ^ 2 := by
  have he :
      ∑ k : Grid n d, ((n:ℝ) * speed k)^2 =
        n * ((Fintype.card (Grid n d):ℝ)/2) := by
    simp only [← speed_sum,sq,sum_mul]
    simp only [mul_sum]
    rw [sum_comm]
    have ht (i : Fin n) : ∑ k : Grid n d, ∑ j, C (k i) * C (k j) =
        (Fintype.card (Grid n d):ℝ)/2 := by
      rw [sum_comm]
      simp [speed_scalar hd]
    simp only [ht,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  simp only [mul_pow,← mul_sum] at he
  have hp : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have hu : (n:ℝ) ≤ 3 := by exact_mod_cast hn
  apply le_of_mul_le_mul_left _ (pow_pos hp 2)
  rw [he]
  linarith only [mul_le_mul_of_nonneg_right hu (show 0 ≤ (n:ℝ)*Fintype.card (Grid n d) by positivity)]


end Light
end Crystal
end Plaquette
