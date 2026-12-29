module

public import Plaquette.MarkRate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Use only the endpoints of the given finite graph. No dimension factor for sites elsewhere on the torus. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Beads
open Filter Topology
variable {E V : Type} [DecidableEq E] [DecidableEq V]
  {A D I : Finset E} {U T : Finset V} {ends : E → Finset V}
  {F : Finset E → Finset V → ℂ} {C L c R ξ δ ε : ℝ} {k : ℕ}

def sites (A : Finset E) (ends : E → Finset V) := A.biUnion ends

def Picked (A : Finset E) (ends : E → Finset V) (T : Finset V) (I : Finset E) :=
  I ⊆ A ∧ (∀ e ∈ I, Disjoint (ends e) T) ∧
  (∀ e ∈ I, ∀ f ∈ I, e ≠ f → Disjoint (star A ends e) (star A ends f)) ∧
  A.card ≤ 64 * I.card

def Growth (A : Finset E) (ends : E → Finset V) (F : Finset E → Finset V → ℂ)
    (R C : ℝ) :=
  ∀ U ⊆ sites A ends, ∀ D ⊆ A, ‖mob (F D) U‖ ≤ (2/R)^U.card * C^A.card

def Thin (A : Finset E) (ends : E → Finset V) (F : Finset E → Finset V → ℂ)
    (c L ξ : ℝ) :=
  ∀ T ⊆ sites A ends, ∀ I, Picked A ends T I → ∀ D ⊆ A \ I,
    ‖mob (fun W => F (D ∪ W) T) I‖ ≤ c^A.card * L^T.card * ξ^I.card

omit [DecidableEq E] in
theorem sites_card (h : Sparse A ends) : (sites A ends).card ≤ 2*A.card := by
  rw [mul_comm]
  exact cover_count fun _ he => (h.pair _ he).le

theorem Thin.reduced (h : Thin A ends F c L (need ε c)) (hs : Sparse A ends)
    (he : 0 < ε) (hc : 0 < c) (hL : 0 ≤ L) (hk : 64 ≤ k) (hl : L ≤ 2^k)
    (hu : U ⊆ sites A ends) (hn : k*U.card ≤ A.card) :
    ‖mob (fun D => mob (F D) U) A‖ ≤ 2^A.card * (2^A.card * (ε/16)^A.card) := by
  rw [mob_cross U A (fun D T => F D T)]
  refine (mob_le (M:=2^A.card * (ε/16)^A.card) ?_).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num)
      ((Nat.le_mul_of_pos_left U.card (by omega : 0 < k)).trans hn)) (by positivity))
  intro T ht
  have ht' := (Nat.mul_le_mul_left k (card_le_card ht)).trans hn
  have ht₀ := (Nat.mul_le_mul_right T.card hk).trans ht'
  obtain ⟨I,hi,hg,hd,hh⟩ := induced hs T (by omega)
  have hu' := h T (ht.trans hu) I ⟨hi,hg,hd,hh⟩
  exact (along hi hu').trans (mul_le_mul
    (pow_le_pow_right₀ (by norm_num) (card_le_card sdiff_subset))
    (mark_thin hc he hL hl ht' hh) (by have := need_pos he hc;positivity) (by positivity))

omit [DecidableEq E] in
theorem Growth.reduced (h : Growth A ends F R C)
    (he : 0 < ε) (hC : ε/16 ≤ C) (hr : 1 < R) (hd : 2 / R ≤ (ε/16/C)^k)
    (hu : U ⊆ sites A ends) (hn : A.card ≤ k*U.card) :
    ‖mob (fun D => mob (F D) U) A‖ ≤ 2^A.card * (2^A.card * (ε/16)^A.card) := by
  refine (mob_le (h U hu)).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact (mark_large hn (by positivity) hC hr hd).trans
    (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num)))

theorem sparse_sum (hs : Sparse A ends) (he : 0 < ε) (hc : 0 < c)
    (hL : 0 ≤ L) (hk : 64 ≤ k) (hl : L ≤ 2^k)
    (hC : ε/16 ≤ C) (hr : 1 < R) (hd : 2 / R ≤ (ε/16/C)^k)
    (hg : Growth A ends F R C) (ht : Thin A ends F c L (need ε c)) :
    ‖mob (fun D => F D (sites A ends)) A‖ ≤ ε^A.card := by
  have ha : mob (fun D => F D (sites A ends)) A = ∑ U ∈ (sites A ends).powerset,
      mob (fun D => mob (F D) U) A := by
    simp only [mob_cross (F:=F),mob_total]
  rw [ha]
  refine (norm_sum_le ..).trans ?_
  calc
    _ ≤ ∑ _ ∈ (sites A ends).powerset, 2^A.card * (2^A.card * (ε/16)^A.card) := by
      refine sum_le_sum fun U hu => ?_
      rcases le_total (k*U.card) A.card with h | h
      · exact ht.reduced hs he hc hL hk hl (mem_powerset.mp hu) h
      exact hg.reduced he hC hr hd (mem_powerset.mp hu) h
    _ ≤ _ := by
      rw [sum_const,card_powerset,nsmul_eq_mul]
      push_cast
      apply (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (sites_card hs)) (by positivity)).trans
      rw [pow_mul,← mul_pow,← mul_pow,← mul_pow]
      exact le_of_eq (by ring)

end Beads
end Plaquette
