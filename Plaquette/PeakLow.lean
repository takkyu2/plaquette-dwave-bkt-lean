module

public import Plaquette.PeakRow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! A constant vector in the original copy basis gives a lower bound even with uncontrolled on-node signs. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace PairScale
open Filter Topology Matrix
set_option synthInstance.maxSize 4096
variable {n k : ℕ} {a t : ℝ}

variable {J : Type} [Fintype J] [Nonempty J] {U : Site n → J → Site n → J → ℝ}
  {r : ℝ}

theorem volume_lower (ht : t ≤ 1) (n : ℕ) : (side n:ℝ) ≤ (side n:ℝ)^(2-t) := by
  exact (Real.rpow_one _).symm.trans_le
    (Real.rpow_le_rpow_of_exponent_le (length_one n) (by linarith))

theorem critical_lower (h : Peak (normalize U) r) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hn : 2048 ≤ n) (hd : ∀ x i j, |U x i x j| ≤ 1)
    (hl : ∀ x i y j, x ≠ y → 1/512*(1+(R (y-x):ℝ))^(-t) ≤ U x i y j) :
    (side n:ℝ)^(2-t)/1024 ≤ r := by
  let f := fun y : Site n => 1/512*(side n:ℝ)^(-t) - if y = 0 then 2 else 0
  have hf (x : Site n) (i : J) (y : Site n) (j : J) : f (y-x) ≤ U x i y j := by
    by_cases he : x = y
    · subst y
      have hh := Real.rpow_le_one_of_one_le_of_nonpos (length_one n) (neg_nonpos.mpr ht)
      simp only [f,sub_self,ite_true]
      linarith [(abs_le.mp (hd x i j)).1]
    simp only [f,ite_eq_right (sub_ne_zero.mpr (Ne.symm he)),sub_zero]
    exact (mul_le_mul_of_nonneg_left (average_minimum n ht (y-x)) (by norm_num)).trans (hl x i y j he)
  apply h.lower
  intro q
  refine le_trans ?_ (signed_row hf q)
  simp only [f,sum_sub_distrib,sum_const,card_univ,card_site,nsmul_eq_mul,Nat.cast_pow,sum_ite_eq',
    mem_univ,ite_true]
  have hp : 2048 ≤ (side n:ℝ) := by exact_mod_cast (show 2048 ≤ side n by unfold side;omega)
  have hh := hp.trans (volume_lower ht' n)
  rw [sub_eq_add_neg,Real.rpow_add (length_pos _),Real.rpow_two] at hh ⊢
  linarith

end PairScale
end Plaquette
