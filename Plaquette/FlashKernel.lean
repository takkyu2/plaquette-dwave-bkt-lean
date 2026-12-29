module

public import Plaquette.FlashCharge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-! Uniform two-point estimates for the short transverse probe, including a separate diagonal bound. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open scoped Plaquette.Seven Matrix.Norms.L2Operator
open Matrix Tensor Plaquette.Lattice
open Mol.Cellar

namespace Dimer
open Crystal Mirror
open Crystal (step)
set_option synthInstance.maxSize 4096
variable {κ : Type} [Fintype κ] [DecidableEq κ] {n d : ℕ}


namespace Fold
open Surface
open Crystal (step)
open scoped Kronecker
variable {ι : Type} [Fintype ι] [DecidableEq ι]

open Surface.Bins Mol.Optic Time
variable {N m : ℕ} {β δ g : ℝ} {I J : Type}


namespace Flash
open Optic.Blink
variable (S : Solid n) (σ : Option Bool)

def matrix (H : Op (Sites n d)) (β δ : ℝ) (x y : Grid n d) (m l : Mark) :=
  quartet (runs H β δ) ticks (sourceAt S σ stage (x,m)) (sourceAt S σ stage (y,l)) /
    Time.partition H β

def kernel (hd : 0 < d) (g β δ : ℝ) (x y : Grid n d) :=
  formOf (matrix S σ ((S.transfer hd).total g) β δ x y) (chargeWeight S σ) / 2

def scale := (Time.mass (chargeWeight S σ)) ^ 2 * Real.exp 8 + 1

theorem scale_ge : 1 ≤ scale S σ := by
  unfold scale
  exact le_add_of_nonneg_left (by positivity)

theorem scale_pos : 0 < scale S σ := lt_of_lt_of_le zero_lt_one (scale_ge S σ)

variable (hd : 0 < d) (hd' : 0 ≤ δ) (ht : δ ≤ β)

theorem tags (x y : Grid n d) (m l : Mark) (u : Fin 4) :
    BoundedTag (fields (tone S σ (stage x) m) (tone S σ (stage y) l) u) := by
  fin_cases u <;> exact tone_cost S σ _ _ _

include hd' ht in
theorem cap (g : ℝ) (x y : Grid n d) :
    |kernel S σ hd g β δ x y| ≤ scale S σ := by
  have h (m l : Mark) : |matrix S σ ((S.transfer hd).total g) β δ x y m l - 0| ≤ Real.exp 8 := by
    rw [sub_zero]
    exact Blink.bounded _ _ ((S.transfer hd).total_sym g) ht hd' (tags S σ x y m l)
  have hh := combine_uniform h (chargeWeight S σ)
  rw [show formOf (fun _ _ : Mark => (0:ℝ)) (chargeWeight S σ) = 0 by simp [formOf],sub_zero] at hh
  rw [kernel,abs_div,scale]
  norm_num
  linarith only [hh,abs_nonneg (formOf (matrix S σ ((S.transfer hd).total g) β δ x y)
    (chargeWeight S σ))]

def productEntry (H : Op (Sites n d)) (β : ℝ) (x y : Grid n d) (m l : Mark) :=
  Time.state H β (value (tone S σ (stage x) m) * value (tone S σ (stage y) l))

theorem product_eq (H : Op (Sites n d)) (β : ℝ) (x y : Grid n d) :
    formOf (productEntry S σ H β x y) (chargeWeight S σ) =
      Time.state H β (realPart σ x * realPart σ y) := by
  rw [← exact_field S σ x,← exact_field S σ y,Finset.sum_mul]
  simp only [Finset.mul_sum,Matrix.smul_mul,Matrix.mul_smul,smul_smul,map_sum,map_smul,
    smul_eq_mul,formOf,productEntry]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [mul_comm (chargeWeight S σ i)]

include hd' ht in
theorem near (hg : 0 ≤ g) (hi : g ≤ 1) (hu : δ ≤ 1/20000)
    {x y : Grid n d} (hne : x ≠ y) :
    |kernel S σ hd g β δ x y - correlation (S.physical d g) β σ x y| ≤
      160000 * scale S σ * δ := by
  let H := (S.transfer hd).total g
  have h (m l : Mark) :
      |matrix S σ H β δ x y m l - productEntry S σ H β x y m l| ≤ 4*(80000*δ)*Real.exp 8 := by
    apply Blink.close _ _ ((S.transfer hd).total_sym g) ht hd' (tags S σ x y m l)
      _ (by positivity) (skew S σ hne m l)
    intro i
    fin_cases i <;> exact tone_slip S σ hd hg hi hu _ _ _
  have hh := combine_uniform h (chargeWeight S σ)
  rw [product_eq] at hh
  rw [kernel,← physical S σ hd g β hne,← sub_div,abs_div,scale]
  rw [abs_of_pos (by norm_num : (0:ℝ) < 2)]
  unfold H at hh
  linarith only [hh,hd']

end Flash
end Fold


end Dimer
end Mol
end Plaquette
