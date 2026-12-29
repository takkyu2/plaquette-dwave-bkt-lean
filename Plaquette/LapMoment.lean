module

public import Plaquette.ChargePay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel

/-! Summed energies of arbitrary strings of oriented differences. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Height
open Tensor

variable {n : ℕ}

theorem shift_lap (z : Site n) : Commute (lap n) (shift n z) := by
  apply Matrix.ext_of_mulVec_single
  intro i
  funext x
  rw [← mulVec_mulVec,← mulVec_mulVec,lap_at,shift_at z (lap n *ᵥ _),lap_at]
  exact sum_congr rfl fun a _ => by
    rw [shift_at,shift_at,shift_at,
      show x + step a + z = x+z+step a by abel,
      show x - step a + z = x+z-step a by abel]

theorem along_lap (n : ℕ) (a : Bool) : Commute (lap n) (along n a) :=
  (shift_lap (step a)).sub_right (Commute.one_right _)

def moment (k : ℕ) (f : Face n) := f ⬝ᵥ (lap n ^ k *ᵥ f)

theorem base (f : Face n) : moment 0 f = f ⬝ᵥ f := by rw [moment,pow_zero,one_mulVec]

theorem coeff_iter (k : ℕ) (f : Face n) (i : Site n) :
    coeff (lap n ^ k *ᵥ f) i = freq i ^ k * coeff f i := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ',← mulVec_mulVec,coeff_lap,ih,pow_succ',mul_assoc]

theorem moment_sum (k : ℕ) (f : Face n) :
    moment k f = ∑ i, freq i ^ k * coeff f i ^ 2 := by
  rw [moment,coeff_dot]
  exact sum_congr rfl fun i _ => by rw [coeff_iter]; ring

theorem moment_nn (k : ℕ) (f : Face n) : 0 ≤ moment k f := by
  rw [moment_sum]
  exact sum_nonneg fun i _ => mul_nonneg (pow_nonneg (level_band i).1 _) (sq_nonneg _)

theorem moment_step (k : ℕ) (f : Face n) :
    moment (k+1) f = ∑ a, moment k (along n a *ᵥ f) := by
  simp only [moment]
  rw [pow_succ',← mulVec_mulVec]
  nth_rw 1 [lap]
  rw [sum_mulVec,dotProduct_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← mulVec_mulVec,dotProduct_mulVec,vecMul_transpose,mulVec_mulVec,
    ((along_lap n i).pow_left k).symm.eq,← mulVec_mulVec]

theorem moment_take (k : ℕ) (f : Face n) (a : Bool) :
    moment k (along n a *ᵥ f) ≤ moment (k+1) f := by
  rw [moment_step]
  exact single_le_sum (f:=fun i => moment k (along n i *ᵥ f))
    (fun i _ => moment_nn _ _) (mem_univ a)

def derivs (is : List Bool) (f : Face n) := is.foldr (fun i g => along n i *ᵥ g) f

theorem deriv_nil (f : Face n) : derivs [] f = f := rfl
theorem deriv_step (i : Bool) (is : List Bool) (f : Face n) :
    derivs (i::is) f = along n i *ᵥ derivs is f := rfl

theorem moment_deriv (k : ℕ) (f : Face n) (is : List Bool) :
    moment k (derivs is f) ≤ moment (k+is.length) f := by
  induction is generalizing k with
  | nil => rw [deriv_nil,List.length_nil,add_zero]
  | cons i is ih =>
    rw [deriv_step,List.length_cons,show k+(is.length+1)=k+1+is.length by omega]
    exact (moment_take _ _ _).trans (ih _)

end Height
end Plaquette
