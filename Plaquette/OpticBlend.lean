module

public import Plaquette.OpticMark
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! A uniform way to combine the separated-bin costs with the normalized kernel. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open Matrix Tensor Plaquette.Lattice
open scoped Plaquette.Seven Matrix.Norms.L2Operator
namespace Optic
open Real
set_option synthInstance.maxSize 4096

open Time
variable {κ : Type} [Fintype κ] [DecidableEq κ] {m : ℕ} {δ : ℝ}

def part (l : Levels) (δ : ℝ) (i j : Fin m) :=
  if i < j then kernel l m δ i j / (8*total l m δ) else 0
def blend (l : Levels) (δ : ℝ) (Y : Fin m → Fin m → Sq κ) :=
  ∑ i, ∑ j, part l δ i j • Y i j

theorem part_sum (l : Levels) (hm : Mesh m δ) :
    (∑ i : Fin m, ∑ j, part l δ i j * (16*shape l (sep δ i j))) = 1 := by
  rw [sum_comm]
  simpa only [part,ite_mul,zero_mul] using normalization l hm

theorem part_abs (l : Levels) (hm : Mesh m δ) :
    (∑ i : Fin m, ∑ j, |part l δ i j|) ≤ 10^20 := by
  have ht := hm.positive l
  have he (i j : Fin m) : |part l δ i j| ≤ |kernel l m δ i j|/(8*total l m δ) := by
    rw [part];split
    · rw [abs_div,abs_of_pos (by positivity : 0 < 8*total l m δ)]
    rw [abs_zero]; positivity
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ => he i j).trans ?_
  simp only [← sum_div]
  rw [div_le_iff₀ (by positivity)]
  linarith only [hm.kernel_l1 l,ht]

theorem blend_buffer (l : Levels) (H : Sq κ) (δ r : ℝ) (Y : Fin m → Fin m → Sq κ) :
    blend l δ (fun i j => buffer H r (Y i j)) = buffer H r (blend l δ Y) := by
  simp only [blend,buffer,Finset.mul_sum,Finset.sum_mul,Matrix.mul_smul,Matrix.smul_mul]

theorem blend_estimate (l : Levels) (hm : Mesh m δ)
    {H : Sq κ} {t a : ℝ} {Y : Fin m → Fin m → Sq κ}
    (ha : 0 ≤ a) (h : ∀ i j, i < j → Estimate H t a (Y i j)) :
    Estimate H t (10^20*a) (blend l δ Y) := by
  have he (i j : Fin m) :
      Estimate H t (|part l δ i j| * a) (part l δ i j • Y i j) := by
    by_cases hh : i < j
    · exact (h i j hh).smul _
    rw [part,ite_eq_right hh,abs_zero,zero_mul,zero_smul]
    exact Estimate.zero _ _
  refine (Estimate.many (d:=univ) fun i _ => Estimate.many (d:=univ) fun j _ => he i j).mono ?_
  simp only [← sum_mul]
  exact mul_le_mul_of_nonneg_right (part_abs l hm) ha

theorem blend_error (l : Levels) (hm : Mesh m δ)
    {H Z : Sq κ} {t a : ℝ} {Y : Fin m → Fin m → Sq κ}
    (ha : 0 ≤ a)
    (h : ∀ i j, i < j → Estimate H t a (Y i j - (16*shape l (sep δ i j)) • Z)) :
    Estimate H t (10^20*a) (blend l δ Y - Z) := by
  have he := blend_estimate l hm ha h
  simp only [blend,smul_sub,sum_sub_distrib,smul_smul,← sum_smul,part_sum l hm,one_smul] at he
  exact he

theorem blend_difference (l : Levels) (hm : Mesh m δ)
    {H : Sq κ} {t a : ℝ} {X Y : Fin m → Fin m → Sq κ}
    (ha : 0 ≤ a) (h : ∀ i j, i < j → Estimate H t a (X i j - Y i j)) :
    Estimate H t (10^20*a) (blend l δ X - blend l δ Y) := by
  have he := blend_estimate l hm ha h
  simpa only [blend,smul_sub,sum_sub_distrib] using he

end Optic
end Mol
end Plaquette
