module

public import Plaquette.OpticExchange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! The finite separated-bin kernel has squared mass very close to the microscopic exchange. -/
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

open Seven.Prism
variable {m : ℕ} {δ : ℝ}

theorem triangular_shell (l : Levels) (r : Bool) (hm : 0 < m) (hp : 0 < δ)
    (hs : δ ≤ 1/10^16) (hg : 10^16 ≤ m*δ) :
    |triangle m δ (shell l r) - (rates l).Jw r / 2| ≤ 1/10^9 := by
  have hi := Seven.Prism.high l.data.u r true false
  have hh := sample_error (clean_of l.data.u).symm hm hp hs hg
    (kets l r (false,true)) hi
  rw [rates,l.data.xy,planar,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  refine hh.trans ?_
  have ht : br (emit l.data.six l.data.eight r true false)
      (emit l.data.six l.data.eight r true false) ≤ 32 := kets_size l r true
  have hu : br (kets l r (false,true)) (kets l r (false,true)) ≤ 32 := kets_size l r false
  linarith only [ht,hu]

theorem shape_estimate (l : Levels) (hm : 0 < m) (hp : 0 < δ)
    (hs : δ ≤ 1/10^16) (hg : 10^16 ≤ m*δ) :
    |2*triangle m δ (fun t => shape l t ^ 2) - (rates l).J| ≤ 2/10^9 := by
  have he := triangle_add m δ (shell l false) (shell l true)
  simp only [shell_pair,triangle_scale] at he
  rw [he]
  have hl : (rates l).J = (rates l).Jw false / 2 + (rates l).Jw true / 2 := by
    simp only [Couplings.Jw,ite_true,Bool.false_eq_true,ite_false];ring
  rw [hl,add_sub_add_comm]
  exact (abs_add_le _ _).trans ((add_le_add (triangular_shell l false hm hp hs hg)
    (triangular_shell l true hm hp hs hg)).trans (by norm_num))

def sep (δ : ℝ) (i j : Fin m) : ℝ := δ*((j.val:ℝ)-i.val)
def lower (l : Levels) (δ : ℝ) (i j : Fin m) := if i < j then shape l (sep δ i j) else 0
def kernel (l : Levels) (m : ℕ) (δ : ℝ) : Sq (Fin m) :=
  Matrix.of fun i j => lower l δ i j + lower l δ j i

theorem kernel_sym (l : Levels) (m : ℕ) (δ : ℝ) : (kernel l m δ).IsSymm := by
  ext i j; exact add_comm _ _

theorem kernel_zero (l : Levels) (δ : ℝ) (i : Fin m) : kernel l m δ i i = 0 := by
  simp [kernel,lower]

theorem kernel_at (l : Levels) (δ : ℝ) {i j : Fin m} (h : i < j) :
    kernel l m δ i j = shape l (sep δ i j) := by
  simp [kernel,lower,h,not_lt.mpr h.le]

theorem triangle_sum_fin (m : ℕ) (f : ℕ → ℕ → ℝ) :
    ∑ j : Fin m, ∑ i : Fin m, (if i < j then f j i else 0) = Surface.sumsOver m f := by
  rw [Surface.sumsOver,← Fin.sum_univ_eq_sum_range (fun j => ∑ i ∈ range j, f j i)]
  refine sum_congr rfl fun j _ => ?_
  simp only [Fin.lt_def]
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < j.val then f j.val i else 0)]
  rw [← sum_filter]
  congr 1
  ext i
  simp only [mem_filter,mem_range]
  exact and_iff_right_of_imp (fun h => lt_trans h j.isLt)

theorem kernel_sq (l : Levels) (m : ℕ) (δ : ℝ) :
    δ * (∑ i, ∑ j, kernel l m δ i j ^ 2) / m =
      2*triangle m δ (fun t => shape l t ^ 2) := by
  have he (i j : Fin m) : kernel l m δ i j ^ 2 =
      lower l δ i j ^ 2 + lower l δ j i ^ 2 := by
    rcases lt_trichotomy i j with h|h|h
    · simp [kernel,lower,h,not_lt.mpr h.le]
    · simp [kernel,lower,h]
    simp [kernel,lower,h,not_lt.mpr h.le]
  have ht : ∑ j : Fin m, ∑ i : Fin m, lower l δ i j ^ 2 =
      Surface.sumsOver m (fun j i => shape l (δ*((j:ℝ)-i))^2) := by
    rw [← triangle_sum_fin]
    simp only [lower,sep,ite_pow,zero_pow two_ne_zero]
  simp only [he,sum_add_distrib,ht]
  rw [sum_comm (f:=fun i j => lower l δ i j^2),ht,triangle]
  ring

end Optic
end Mol
end Plaquette
