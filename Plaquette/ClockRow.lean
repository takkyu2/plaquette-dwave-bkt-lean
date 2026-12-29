module

public import Plaquette.ClockCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Cyclic rows of a segmented imaginary-time circle with a residual gap below one interval. -/
@[expose] public section
noncomputable section
open Matrix Finset NormedSpace
namespace Plaquette
open scoped Matrix.Norms.L2Operator
namespace Lattice
open Tensor Local


variable {κ : Type} [Fintype κ] [DecidableEq κ]

namespace Time

open Surface
namespace Band
variable {N : ℕ} {β x y z d : ℝ}

def skip (F : ℝ → ℝ) (u v : Fin N) := if u = v then 0 else F (lag u v)

def shell (j : Fin N) := 80 * ((j.val:ℝ)+1)

theorem flip_shell (j : Fin N) : shell j.rev = 80*((N:ℝ)+1)-shell j := by
  rw [shell,shell,Fin.val_rev,Nat.cast_sub (by omega)]
  push_cast; ring

theorem roll (u : Fin (N+1)) (j : Fin N) :
    lag u (u+j.succ) = shell j ∨ lag u (u+j.succ) = shell j.rev := by
  rw [lag,Fin.val_add_eq_ite,Fin.val_succ]
  split
  · next h =>
      right
      rw [Nat.cast_sub h,flip_shell,shell]
      push_cast
      rw [abs_of_nonpos (by linarith only [show (j.val : ℝ) < N by exact_mod_cast j.isLt])]
      ring
  · left
    push_cast
    rw [abs_of_nonneg (by linarith only [Nat.cast_nonneg (α := ℝ) j.val]),shell]
    ring

theorem cyclic_price (F : ℝ → ℝ) (A : Fin N → ℝ) (c : ℝ)
    (h : ∀ j, A j + A j.rev ≤ c*F (shell j)) (u : Fin (N+1)) :
    2 * (∑ j, A j) ≤ c * ∑ v, skip F u v := by
  rw [← Equiv.sum_comp (Equiv.addLeft u) (skip F u),Fin.sum_univ_succ]
  simp only [Equiv.coe_addLeft,add_zero,skip,ite_true,zero_add,
    show ∀ j : Fin N, u ≠ u + j.succ from fun j e =>
      (Fin.succ_ne_zero j) (add_left_cancel ((Eq.trans e.symm (add_zero u).symm))),
    ite_false]
  rw [show 2 * (∑ j, A j) = ∑ j, (A j + A j.rev) by
    rw [sum_add_distrib,show (∑ j : Fin N, A j.rev) = ∑ j, A j from Equiv.sum_comp Fin.revPerm A,two_mul]]
  rw [Finset.mul_sum]
  refine sum_le_sum fun j _ => ?_
  rcases roll u j with he | he
  · rw [he]; exact h j
  · rw [he,add_comm]
    simpa only [Fin.rev_rev] using h j.rev

def fade (d t : ℝ) := Real.exp (-t*d)

theorem fade_pos (d t : ℝ) : 0 < fade d t := Real.exp_pos _

theorem fade_add (d t u : ℝ) : fade d (t+u) = fade d t * fade d u := by
  rw [fade,fade,fade,← Real.exp_add]
  congr 1; ring

theorem fade_zero (d : ℝ) : fade d 0 = 1 := by simp [fade]

theorem fade_anti (hd : 0 ≤ d) {t u : ℝ} (htu : t ≤ u) : fade d u ≤ fade d t :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg htu) hd)

theorem fade_one (hd : 0 ≤ d) (t : ℝ) (ht : 0 ≤ t) : fade d t ≤ 1 :=
  (fade_anti hd ht).trans_eq (fade_zero d)

def lossStep (d : ℝ) (j : Fin N) :=
  fade d (shell j+80) - fade d (shell j+160)

theorem loss_charge (d : ℝ) (j : Fin N) :
    lossStep d j ≤ 80*d * fade d (shell j+80) := by
  have he := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-80*d)) (fade_pos d (shell j+80)).le
  unfold lossStep
  rw [show shell j+160 = 80+(shell j+80) by ring,fade_add d 80]
  unfold fade at *
  linarith only [he]

theorem loss_exact (d : ℝ) (N : ℕ) :
    ∑ j : Fin N, lossStep d j = fade d 160 * (1-fade d (80*N)) := by
  let f (k : ℕ) := fade d (160+80*k)
  have he (j : Fin N) : lossStep d j = f j.val - f (j.val+1) := by
    unfold lossStep f shell; push_cast
    congr 2 <;> ring
  rw [sum_congr rfl (fun i _ => he i), Fin.sum_univ_eq_sum_range (fun i => f i - f (i+1)),
    sum_range_sub']
  simp only [f,Nat.cast_zero,mul_zero,fade_zero,fade_add]
  ring

end Band


end Time

end Lattice
end Plaquette
