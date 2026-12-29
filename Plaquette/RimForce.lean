module

public import Plaquette.GateReveal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! An odd seam parity on fewer than L edges exposes an odd vertex on every square torus. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Odd
open scoped symmDiff

open Net
variable {n : ℕ}

def rim (n : ℕ) (i : Bool) := (univ : Finset (Bond n)).filter
  fun e => e.2 = i ∧ (coord i e.1).val + 1 = side n

theorem rim_size (n : ℕ) (i : Bool) : (rim n i).card ≤ side n := by
  let f : Bond n → Coord n := fun e => coord (!i) e.1
  have hi : Set.InjOn f (rim n i) := by
    intro e he g hg h
    obtain ⟨h₁,h₂⟩ := (mem_filter.mp he).2
    obtain ⟨h₃,h₄⟩ := (mem_filter.mp hg).2
    have hc : coord i e.1 = coord i g.1 := by
      rw [← ZMod.natCast_zmod_val (coord i e.1),← ZMod.natCast_zmod_val (coord i g.1),
        Nat.add_right_cancel (h₂.trans h₄.symm)]
    exact Prod.ext (by cases i; exact Prod.ext hc h; exact Prod.ext h hc) (h₁.trans h₃.symm)
  rw [← card_image_of_injOn hi]
  exact (card_le_univ _).trans_eq (ZMod.card _)

theorem endpoint_tag (x : Site n) (e : Bond n) :
    tag (starAt x) e = tag {e.1} x * tag {tip e} x := by
  by_cases ha : e.1 = x
  · subst x; simp [tag,star_iff,Ne.symm (tip_ne e)]
  by_cases hb : tip e = x
  · subst x; simp [tag,star_iff,tip_ne e]
  simp [tag,star_iff,ha,hb,Ne.symm ha,Ne.symm hb]

theorem boundary_product (X : Finset (Site n)) (e : Bond n) :
    (∏ x ∈ X, tag (starAt x) e) = tag X e.1 * tag X (tip e) := by
  simp only [endpoint_tag,prod_mul_distrib]
  change parity {e.1} X * parity {tip e} X = _
  rw [parity_symm {e.1},parity_symm {tip e}]
  simp [parity]

theorem rim_odd_vertex (i : Bool) (A : Finset (Bond n))
    (ha : A.card < side n) (hp : parity A (rim n i) = -1) :
    ∃ x, parity A (starAt x) = -1 := by
  have hc : (A.image (fun e => coord i e.1)).card < (univ : Finset (Coord n)).card := by
    rw [card_univ,ZMod.card]; exact card_image_le.trans_lt ha
  obtain ⟨k,_,hk⟩ := exists_mem_notMem_of_card_lt_card hc
  let X := (univ : Finset (Site n)).filter (fun x => (coord i x).val ≤ k.val)
  have hx (e : Bond n) (he : e ∈ A) :
      tag X e.1 * tag X (tip e) = tag (rim n i) e := by
    have ht := strip_diff i k e fun h => hk (mem_image.mpr ⟨e,he,h⟩)
    simp only [tag,X,rim,mem_filter,mem_univ,true_and]
    simp only [strip,cross,Bool.false_eq_true,ite_false] at ht
    split_ifs at ht ⊢ <;> norm_num at ht <;> norm_num
  by_contra hh
  push Not at hh
  have hp' (x : Site n) := (parity_cases A (starAt x)).resolve_right (hh x)
  have ht : (∏ x ∈ X, parity A (starAt x)) = parity A (rim n i) := by
    simp only [parity_symm A]
    unfold parity
    rw [prod_comm]
    exact prod_congr rfl fun e he => (boundary_product X e).trans (hx e he)
  simp [hp',hp] at ht
  linarith

theorem rim_response (F : Finset (Bond n) → ℂ) (i : Bool) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ A t : Finset (Bond n), A.card = side n → t.card ≤ 5*side n → ‖probe F A t‖ ≤ M)
    (hg : ∀ x s, F (s ∆ starAt x) = F s) :
    ‖F (rim n i) - F ∅‖ ≤ 2 * (4^side n*M) := by
  refine gate_total F hM (rim_size n i) ?_ h
  intro A ha hp
  obtain ⟨x,hx⟩ := rim_odd_vertex i A ha hp
  exact ⟨starAt x,stars_card x,hx,hg x⟩

end Odd
end Plaquette
