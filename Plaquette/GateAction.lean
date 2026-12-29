module

public import Plaquette.SignPlate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A partial parity projection has a character on the revealed set and inherits every gauge symmetry of the trace. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Odd
open scoped symmDiff

variable {E : Type} [DecidableEq E] {A B U s : Finset E} {e : E}
    (F : Finset E → ℂ)

theorem gate_single (hd : Disjoint A B) (he : e ∈ A ∪ B) (s : Finset E) :
    gate F A B (s ∆ {e}) = (tag A e : ℂ) * gate F A B s := by
  rcases mem_union.mp he with ha|hb
  · rw [tag,ite_eq_left ha,← insert_erase ha,gate_odd F _ (notMem_erase _ _),
      gate_odd F _ (notMem_erase _ _),symmDiff_symmDiff_cancel_right]
    push_cast
    ring
  have h := disjoint_right.mp hd hb
  rw [tag,ite_eq_right h,← insert_erase hb,gate_even F _ (notMem_erase _ _),
    gate_even F _ (notMem_erase _ _),symmDiff_symmDiff_cancel_right,
    Complex.ofReal_one,one_mul,add_comm]

theorem gate_known (hd : Disjoint A B) (hu : U ⊆ A ∪ B) (s : Finset E) :
    gate F A B (s ∆ U) = (parity A U : ℂ) * gate F A B s := by
  induction U using Finset.induction_on generalizing s with
  | empty => simp [parity,no_flips]
  | @insert e U he ih =>
    rw [flip_insert' s he,ih (Subset.trans (subset_insert _ _) hu),
      gate_single F hd (hu (mem_insert_self _ _))]
    unfold parity
    rw [prod_insert he,Complex.ofReal_mul]
    ring

theorem gate_persistent (h : ∀ s, F (s ∆ U) = F s) (A B s : Finset E) :
    gate F A B (s ∆ U) = gate F A B s := by
  unfold gate probe
  refine sum_congr rfl fun t _ => mob_congr fun p _ => ?_
  rw [symmDiff_right_comm s U t,symmDiff_right_comm _ U p,h]

theorem gate_advance (hd : Disjoint A B) (h : ∀ t, F (t ∆ U) = F t)
    (hp : parity A U = -1) (s : Finset E) :
    2 * ‖gate F A B s‖ = ‖gate F A B (s ∆ (U \ (A ∪ B))) - gate F A B s‖ := by
  let W := U ∩ (A ∪ B)
  have hw : parity A W = -1 := by
    have he : W ∩ A = U ∩ A := by ext; simp only [W,mem_inter,mem_union]; tauto
    rwa [parity_eq A W,he,← parity_eq]
  have hs : U \ (A ∪ B) = U ∆ W := by
    ext
    simp only [W,mem_sdiff,mem_symmDiff,mem_inter,mem_union]
    tauto
  rw [hs,← symmDiff_assoc,gate_known F hd (show W ⊆ _ from inter_subset_right),
    gate_persistent F h,hw,Complex.ofReal_neg,Complex.ofReal_one,neg_one_mul,
    show ∀ u : ℂ, -u - u = -(2*u) from fun u => by ring,norm_neg,norm_mul]
  norm_num

end Odd
end Plaquette
