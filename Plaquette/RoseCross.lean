module

public import Plaquette.RoseJensen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Sum of squared near currents on an arbitrary subset of one parity. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Surface
open Tensor
namespace Rose
set_option synthInstance.maxSize 4096

variable {I : Type} [Fintype I] [DecidableEq I]

variable {d : ℕ} {S : Type} [Fintype S]
open Crystal
open Flow (length length_pos length_card)

variable {φ : Form I} {U : S → Planes I d} {B w : ℝ}


def common (i j : Cycle d) := ∃ t : Cycle d, j = i+(t+t)

omit [Fintype I] [DecidableEq I] in
theorem sep_trivial [Subsingleton S] (φ : Form I) (x : Block S I) : sep φ x x = 0 := by
  cases isEmpty_or_nonempty S with
  | inl h => simp [sep_eq,total,same]
  | inr h =>
    let _ : Unique S := uniqueOfSubsingleton (Classical.choice h)
    simp [sep_eq,total,same]

structure Input (φ : Form I) (U : S → Planes I d) (B C w : ℝ) where
  tests : ∀ s, Test φ (U s) B w
  psd : Positive φ U
  hb : 0 ≤ B
  hc : 0 ≤ C
  hw : 0 ≤ w
  small : length d * w ≤ B ∨ Subsingleton S
  edge_bound : ∀ i, total φ (near U i) (near U i) ≤ C*(w*w / length d)*Fintype.card S
  fault_bound : ∀ i, total φ (fault U i) (fault U i) ≤ C*(w*w)*(w*w)*Fintype.card S
  cross : ∀ i j, i ≠ j → common i j → total φ (near U i) (near U j) ≤ 0

variable {C : ℝ}

omit [Fintype I] [DecidableEq I] in
theorem total_sum (φ : Form I) {J : Type} (s : Finset J) (A : J → Block S I) :
    total φ (∑ i ∈ s, A i) (∑ j ∈ s, A j) =
      ∑ i ∈ s, ∑ j ∈ s, total φ (A i) (A j) := by
  simp only [total,Finset.sum_apply]
  rw [sum_comm,sum_mul,map_sum,← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum,map_sum,← sum_neg_distrib]

namespace Input

variable (h : Input φ U B C w)

include h

theorem diag {X : Block S I} {q : ℝ} (hx : ∀ s, Cost (h.tests s) (X s) q) :
    |same φ X X| ≤ B*q*q*Fintype.card S := by
  rw [same,abs_neg]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ =>
    (hx i).charge (hx i) h.hb).trans_eq ?_)
  rw [sum_const,nsmul_eq_mul,card_univ,mul_comm]

theorem near_total (s : Finset (Cycle d)) (hs : ∀ i ∈ s, ∀ j ∈ s, common i j) :
    total φ (∑ i ∈ s, near U i) (∑ i ∈ s, near U i) ≤ C*(w*w)*Fintype.card S := by
  rw [total_sum]
  have hcard : (s.card : ℝ) ≤ length d := by rw [← length_card]; exact_mod_cast card_le_univ _
  have hL := length_pos d
  have hc := h.hc
  have hw := h.hw
  apply le_trans (b:=∑ _i ∈ s, C*(w*w / length d)*Fintype.card S)
  · refine sum_le_sum fun i hi => ?_
    rw [← add_sum_erase _ _ hi]
    have hn : (∑ j ∈ s.erase i, total φ (near U i) (near U j)) ≤ 0 :=
      sum_nonpos fun j hj => h.cross i j (mem_erase.mp hj).1.symm (hs i hi j (mem_erase.mp hj).2)
    exact (add_le_of_nonpos_right hn).trans (h.edge_bound i)
  · rw [sum_const,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq ?_
    field_simp

end Input

end Rose
end Surface
end Plaquette
