module

public import Plaquette.WatchPair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp

/-! The lost part of the two-time average is uniformly small, including coincident blocks. -/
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


variable (w : Interior N m δ β)
include w


theorem mean_gap (ht : (4*(m:ℝ))^6 ≤ (1/10^20)*N)
    (P R : Fin N → Fin N → ℝ) (hp : ∀ i j, |P i j| ≤ (4*(m:ℝ))^6)
    (hr : ∀ i j, |R i j| ≤ 1)
    (he : ∀ i j, 4176 ≤ lag i j → |P i j - R i j| ≤ 1/10^10) :
    |timeMean N P - timeMean N R| ≤ 1/10^8 := by
  have hn : (0:ℝ) < N := by exact_mod_cast w.many
  have hu : 1 ≤ (4*(m:ℝ))^6 := one_le_pow₀ (by linarith only [w.mesh.many])
  have hj (i j : Fin N) : |P i j - R i j| ≤
      1/10^10 + (if lag i j < 4176 then 2*(4*(m:ℝ))^6 else 0) := by
    split
    · linarith only [abs_sub (P i j) (R i j),hp i j,hr i j,hu]
    next h => rw [add_zero]; exact he i j (le_of_not_gt h)
  rw [timeMean,timeMean,← sub_div,abs_div,abs_of_nonneg (sq_nonneg (N:ℝ)),
    div_le_iff₀ (by positivity)]
  simp only [← sum_sub_distrib]
  apply le_trans (abs_sum_le_sum_abs _ _)
  refine le_trans (sum_le_sum (g := fun _ => (N:ℝ)*(1/10^8)) (fun i _ => ?_)) ?_
  · apply ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => hj i j)).trans
    rw [sum_add_distrib,← sum_filter]
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    have hh : (#{j | lag i j < 4176}:ℝ) ≤ 106 := by exact_mod_cast near_count i
    linarith only [hn,ht,mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ 2*(4*(m:ℝ))^6)]
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]; exact le_of_eq (by ring)

variable [Nonempty κ] (A : ArrayData κ n d) (F : A.net.Transfer)

theorem mean_inside (hg : 0 < g) (hi : g ≤ 1/10^1000)
    (ht : (4*(m:ℝ))^6 ≤ (1/10^20)*N)
    (v : Grid n d → ℝ) :
    |formOf (Light.full (A.readings (F.total g) β δ m N)) v -
      timePair (Optic.unit m δ • F.total g) (β/Optic.unit m δ) N
        (mix v (A.adjust g)) (mix v (A.adjust g))| ≤ mass v ^ 2 * (1/10^8) := by
  rw [mix_time]
  refine combine_uniform (fun x y => mean_gap w ht _ _
    (fun u v => watch_bound w A F g u v x y) (fun u v => ?_)
    (fun _ _ he => long_pair w A F hg hi he x y)) _
  have h₀ := (ArrayData.relax_more hi).trans (by norm_num : ((1:ℝ)/10^120)^4 ≤ 10^(-60:ℤ))
  exact (Time.pair_bound ((F.total_sym g).smul _) (lag_pos u v)
    ((lag_lt u v).le.trans w.le) (A.adjust_norm hg.le h₀ x)
    (A.adjust_norm hg.le h₀ y)).trans (by norm_num)

omit w in
theorem mean_watch (w' : Window N m δ β) (A : ArrayData κ n d) (F : A.net.Transfer)
    (hg : 0 < g) (hi : g ≤ 1/10^1000) (hc : 1 ≤ β*g^2)
    (v : Grid n d → ℝ) :
    |formOf (Light.full (A.readings (F.total g) β δ m N)) v -
      timePair (Optic.unit m δ • F.total g) (β/Optic.unit m δ) N
        (mix v (A.adjust g)) (mix v (A.adjust g))| ≤ mass v ^ 2 * (1/10^8) := by
  exact mean_inside w'.inside A F hg hi
    ((le_mul_of_one_le_left (by positivity) hc).trans (w'.contact hg hi)) v

end Fold


end Dimer
end Mol
end Plaquette
