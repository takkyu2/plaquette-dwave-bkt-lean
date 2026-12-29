module

public import Plaquette.SourceCurrent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Unnormalised projections prescribing odd and even electron currents independently on two sets of bonds. No information about all remaining bonds is discarded. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Odd
open scoped symmDiff


variable {E : Type} [DecidableEq E] {A B U s : Finset E} {e : E}
    (F : Finset E → ℂ)

def tag (A : Finset E) (e : E) : ℝ := if e ∈ A then -1 else 1
def parity (A U : Finset E) := ∏ e ∈ U, tag A e

theorem tag_sq (A : Finset E) (e : E) : tag A e * tag A e = 1 := by
  unfold tag; split <;> simp

theorem tag_toggle (s t : Finset E) (e : E) :
    tag (s ∆ t) e = tag s e * tag t e := by
  by_cases h : e ∈ s <;> by_cases k : e ∈ t <;> simp [tag,mem_symmDiff,h,k]

theorem parity_eq (A U : Finset E) : parity A U = (-1 : ℝ)^(U ∩ A).card := by
  rw [parity, show U ∩ A = U.filter (· ∈ A) by ext; simp, ← prod_const,prod_filter]; rfl

theorem parity_symm (A U : Finset E) : parity A U = parity U A := by
  rw [parity_eq,inter_comm,← parity_eq]

theorem parity_cases (A U : Finset E) : parity A U = 1 ∨ parity A U = -1 := by
  have h : parity A U * parity A U = 1 := by
    simp [parity,← Finset.prod_mul_distrib,tag_sq]
  exact mul_eq_zero.mp (show (parity A U - 1)*(parity A U - -1) = 0 by linarith)
    |>.imp sub_eq_zero.mp sub_eq_zero.mp

theorem no_flips (s : Finset E) : s ∆ ∅ = s := symmDiff_bot s

theorem flip_insert (h : e ∉ U) : U ∆ {e} = insert e U := by
  rw [Finset.symmDiff_eq_union (by simpa),union_singleton]

theorem flip_insert' (s : Finset E) (h : e ∉ U) :
    s ∆ insert e U = s ∆ {e} ∆ U := by
  rw [← flip_insert h,← symmDiff_assoc,symmDiff_right_comm]

theorem size_flip (s t : Finset E) : (s ∆ t).card ≤ s.card + t.card :=
  (card_le_card symmDiff_subset_union).trans (card_union_le _ _)

def probe (A s : Finset E) := mob (fun t => F (s ∆ t)) A

theorem probe_insert (s : Finset E) (h : e ∉ A) :
    probe F (insert e A) s = probe F A (s ∆ {e}) - probe F A s := by
  unfold probe
  rw [mob_insert _ h]
  exact congrArg (· - _) (mob_congr fun t ht => by rw [flip_insert' s (mt (@ht e) h)])

def gate (A B s : Finset E) := ∑ t ∈ B.powerset, probe F A (s ∆ t)

theorem gate_odd (s : Finset E) (h : e ∉ A) :
    gate F (insert e A) B s = gate F A B (s ∆ {e}) - gate F A B s := by
  rw [gate,gate,gate,← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by rw [probe_insert F _ h,symmDiff_right_comm]

theorem gate_even (s : Finset E) (h : e ∉ B) :
    gate F A (insert e B) s = gate F A B s + gate F A B (s ∆ {e}) := by
  rw [gate,gate,gate,sum_powerset_insert h]
  exact congrArg (_ + ·) (sum_congr rfl fun t ht => by
    rw [flip_insert' s (fun he => h (mem_powerset.mp ht he))])

end Odd
end Plaquette
