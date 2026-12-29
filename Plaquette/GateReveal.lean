module

public import Plaquette.GateGrow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A noncontractible change of boundary sign costs only a fixed exponential times a projection forcing L odd edges. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Odd
open scoped symmDiff

variable {E : Type} [DecidableEq E] {A B U s : Finset E} {e : E}
    (F : Finset E → ℂ)

variable {D : Finset E} {M : ℝ} {N : ℕ}

theorem gate_resolved (hM : 0 ≤ M) (hd : Disjoint A B) (he : A ∪ B = D)
    (hc : D.card ≤ N) (hf : Forces F D N)
    (h : ∀ A t : Finset E, A.card = N → t.card ≤ 5*N → ‖probe F A t‖ ≤ M) :
    ‖gate F A B D - gate F A B ∅‖ ≤ 2 * (4^N*M) := by
  have hh := gate_known F hd he.ge ∅
  rw [symmDiff_comm,no_flips] at hh
  rcases parity_cases A D with hp|hp
  · rw [hh,hp,Complex.ofReal_one,one_mul,sub_self,norm_zero]; positivity
  rw [hh,hp,Complex.ofReal_neg,Complex.ofReal_one,neg_one_mul,
    show ∀ u : ℂ, -u - u = -(2*u) from fun u => by ring,norm_neg,norm_mul]
  norm_num
  have ha : A.card ≤ N := (card_le_card (show A ⊆ D by rw [← he]; exact subset_union_left)).trans hc
  have hb : B.card ≤ N := (card_le_card (show B ⊆ D by rw [← he]; exact subset_union_right)).trans hc
  have ht := gate_grow F hM hd he.ge hb (s:=∅) (by simp) hp hf h
    (N-A.card) (Nat.add_sub_of_le ha)
  have hj : (2:ℝ)^(N-A.card) ≤ 2^N := pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
  have hi := ht.trans (mul_le_mul_of_nonneg_right hj (by positivity))
  rw [← mul_assoc,← mul_pow,show (2:ℝ)*2=4 by norm_num] at hi
  linarith

theorem gate_reveal (hM : 0 ≤ M) (hc : D.card ≤ N) (hf : Forces F D N)
    (h : ∀ A t : Finset E, A.card = N → t.card ≤ 5*N → ‖probe F A t‖ ≤ M)
    (U : Finset E) (hd : Disjoint A B) (hu : Disjoint U (A ∪ B)) (he : U ∪ (A ∪ B) = D) :
    ‖gate F A B D - gate F A B ∅‖ ≤ 2 * (4^N*M) := by
  induction U using Finset.induction_on generalizing A B with
  | empty => rw [empty_union] at he; exact gate_resolved F hM hd he hc hf h
  | @insert e U he' ih =>
    obtain ⟨hen,hu⟩ := disjoint_insert_left.mp hu
    obtain ⟨ha,hb⟩ := not_or.mp (mt mem_union.mpr hen)
    rw [insert_union] at he
    have hx : Disjoint U (insert e (A ∪ B)) := disjoint_insert_right.mpr ⟨he',hu⟩
    have ho := ih (disjoint_insert_left.mpr ⟨hb,hd⟩) (by rw [insert_union]; exact hx)
      (by rw [insert_union,union_insert,he])
    have hv := ih (disjoint_insert_right.mpr ⟨ha,hd⟩) (by rw [union_insert]; exact hx)
      (by rw [union_insert,union_insert,he])
    have hr := (norm_sub_le _ _).trans (add_le_add hv ho)
    rw [gate_even F _ hb,gate_even F _ hb,gate_odd F _ ha,gate_odd F _ ha,
      show ∀ x y z w : ℂ, x + y - (z+w) - (y-x-(w-z)) = 2*(x-z) from
        fun _ _ _ _ => by ring,norm_mul] at hr
    norm_num at hr
    linarith

theorem gate_total (hM : 0 ≤ M) (hc : D.card ≤ N) (hf : Forces F D N)
    (h : ∀ A t : Finset E, A.card = N → t.card ≤ 5*N → ‖probe F A t‖ ≤ M) :
    ‖F D - F ∅‖ ≤ 2 * (4^N*M) := by
  simpa only [gate,probe,powerset_empty,sum_singleton,mob_empty,no_flips] using
    gate_reveal F hM hc hf h D (A:=∅) (B:=∅) (by simp) (by simp) (by simp)

end Odd
end Plaquette
