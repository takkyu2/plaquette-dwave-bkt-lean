module

public import Plaquette.EvenFib
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Represent the unchanged bonds by a Gaussian supported on even electron currents. All odd edges are then necessarily marked. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Veil
open scoped Classical
open Harmonic Polymer Seed.Coat Filter Topology
variable {n : ℕ} {A B T U : Part n} {w : Winding} {e f : Bond n}
  {j k : Current n} {x y : Site n} {p q r a b d : ℝ}

open Height
variable {u v t : Current n} {F H : Errors n} {N : ℕ}

open Coarse.Choices

def pairBase (a : ℝ) (k : ℤ) := if Even k then base a (k/2) else 0
def red (a : ℝ) (F : Errors n) (A : Part n) (k : Current n) :=
  F A (cut A k) * ∏ e ∈ Aᶜ, pairBase a (k e)

theorem stains_in (h : red a F A k ≠ 0) : stains k ⊆ A := by
  intro e he
  by_contra hn
  exact h (by rw [red,prod_eq_zero (mem_compl.mpr hn) (by simp [pairBase,stain_iff.mp he]),mul_zero])

theorem base_even (a : ℝ) (k : ℤ) : pairBase a (k+k) = base a k := by
  rw [pairBase,ite_eq_left (show Even (k+k) from ⟨k,rfl⟩),show (k+k)/2 = k by omega]

theorem combine_cut (A : Part n) (u : Current n) (hj : On A j) :
    cut A (combine u j) = combine (cut A u) j := by
  funext e
  by_cases he : e ∈ A
  · simp [combine,cut,he]
  simp [combine,cut,he,hj e he]

theorem combine_red (a : ℝ) (F : Errors n) (u : Current n) (hj : On A j) :
    red a F A (combine u j) = F A (combine (cut A u) j) * outer a A u := by
  rw [red,combine_cut _ _ hj,outer]
  refine congrArg (_ * ·) (prod_congr rfl fun e he => ?_)
  simp only [combine,Pi.add_apply,hj _ (mem_compl.mp he),add_zero,base_even]

def assigned (a : ℝ) (F : Errors n) (A : Part n) (x y : Site n) (j k : Current n) :=
  if Source x y k ∧ stains k = stains j then share A j * red a F A k else 0

theorem assign_exact (a : ℝ) (F : Errors n) (x y : Site n) (A : Part n) (k : Current n) :
    ∑ j ∈ box A 1, assigned a F A x y j k =
    if Source x y k ∧ Clear (stains k) then red a F A k else 0 := by
  by_cases hs : Source x y k
  · by_cases hc : Clear (stains k)
    · by_cases he : red a F A k = 0
      · simp [assigned,he]
      have hp := pile_pos (stains_in he) hc hs.tame
      simpa only [assigned,hs,hc,true_and,ite_true,sum_mul,ite_mul,zero_mul,
        div_self hp.ne',one_mul] using congrArg (· * red a F A k) (share_sum A k)
    rw [ite_eq_right (by simp [hc])]
    refine sum_eq_zero fun j _ => ?_
    unfold assigned
    split
    · rename_i he
      rw [he.2] at hc
      simp [share,tick,hc]
    rfl
  simp [assigned,hs]


end Veil
end Plaquette
