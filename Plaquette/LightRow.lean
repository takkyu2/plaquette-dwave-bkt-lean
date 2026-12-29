module

public import Plaquette.LightBand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Remove the contact diagonal as a signed spatial array before applying the spectral estimates. -/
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

open Matrix Tensor Plaquette.Lattice Plaquette.Lattice.Time Plaquette.Lattice.Time.Band Surface
open scoped Matrix.Norms.L2Operator
variable {κ : Type} [Fintype κ] [DecidableEq κ] {N : ℕ} {β α : ℝ}

abbrev Readings (n d N : ℕ) := Fin N → Fin N → Table n d

def full (R : Readings n d N) : Table n d :=
  fun x y => timeMean N fun u v => R u v x y

def debit (α : ℝ) (R : Readings n d N) : Table n d :=
  fun x y => -(80*α) * (∑ u, R u u x y) / N

theorem full_form (R : Readings n d N) (w : Grid n d → ℝ) :
    formOf (full R) w = timeMean N fun u v => formOf (R u v) w := by
  simp only [full,timeMean,formOf,← mul_div_assoc,Finset.mul_sum,← Finset.sum_div]
  rw [Time.two_sums]

theorem debit_form (α : ℝ) (R : Readings n d N) (w : Grid n d → ℝ) :
    formOf (debit α R) w = -(80*α) * (∑ u, formOf (R u u) w) / N := by
  simp only [debit,formOf,← mul_div_assoc,← sum_div]
  have hh (i j : Grid n d) :
      w i*w j*(-(80*α)*(∑ u, R u u i j)) =
      -(80*α)*∑ u, w i*w j*R u u i j := by rw [← mul_sum,mul_left_comm]
  simp only [hh,← mul_sum (a:= -(80*α))]
  congr 2
  rw [sum_comm (s:=univ) (t:=univ) (f:=fun u i => ∑ j, w i*w j*R u u i j)]
  exact sum_congr rfl fun i _ => sum_comm

theorem debit_bound (ha : 0 < α) {R : Readings n d (N+1)}
    (he : ∀ u x y, 80*α*|R u u x y| ≤ 0.000001) (x y : Grid n d) :
    |debit α R x y| ≤ 0.000001 := by
  rw [debit,abs_div,abs_mul,abs_neg,abs_of_pos (by positivity : 0 < 80*α),
    abs_of_pos (by positivity : 0 < ((N+1:ℕ):ℝ)),div_le_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)).trans ?_
  rw [mul_sum]
  refine (sum_le_sum fun u _ => he u x y).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_fin,mul_comm]

theorem split_price {H : Sq κ} {B : Grid n d → Sq κ} {R : Readings n d (N+1)}
    (hd : ∀ u v, u ≠ v → ∀ w : Grid n d → ℝ,
      Time.pair H β (lag u v) (mix w B) (mix w B) = formOf (R u v) w)
    (α : ℝ) (w : Grid n d → ℝ) :
    amount H β α N (mix w B) =
      80*((N:ℝ)+1)*α*formOf (full R) w + formOf (debit α R) w := by
  have he (u v : Fin (N+1)) :
      Band.skip (fun t => Time.pair H β t (mix w B) (mix w B)) u v =
        formOf (R u v) w - if u = v then formOf (R u u) w else 0 := by
    by_cases h : u = v
    · simp [Band.skip,h]
    simp [Band.skip,h,hd u v h]
  simp only [amount,Band.row,he,sum_sub_distrib,sum_ite_eq,mem_univ,ite_true,← mul_sum,
    full_form,debit_form,timeMean,Nat.cast_add,Nat.cast_one]
  field_simp
  ring

end Light
end Crystal
end Plaquette
