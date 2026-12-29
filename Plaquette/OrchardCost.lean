module

public import Plaquette.Orchard
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Compare deletion ratios by telescoping the insertion prices on the same sequence of subsets. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Polymer
namespace Orchard
open scoped Classical

variable {α : Type} [DecidableEq α] {A B D E : Finset α} {G : Contact α}
    {u v w : α → ℂ} {x : α} {K m : ℕ} {δ : ℝ}


theorem two_terms {a b c d : ℂ} {r s m n p q : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) (ha' : ‖a⁻¹‖ ≤ r) (hb' : ‖b⁻¹‖ ≤ s)
    (hr' : 1 ≤ r) (hc : ‖c‖ ≤ m) (hs : 1 ≤ s) (hn : 1 ≤ n)
    (hp : ‖a-b‖ ≤ p) (hq : ‖c-d‖ ≤ m*n*q) :
    ‖a⁻¹*c-b⁻¹*d‖ ≤ (r*m)*(s*n)*(p+q) := by
  have hr := (norm_nonneg _).trans ha'
  have hm := (norm_nonneg _).trans hc
  have hp' := (norm_nonneg _).trans hp
  have hq' := (norm_nonneg _).trans hq
  have ht := zero_le_one.trans hs
  rw [show a⁻¹*c-b⁻¹*d = (a⁻¹*(b-a)*b⁻¹)*c + b⁻¹*(c-d) by field_simp;ring]
  refine (norm_add_le ..).trans ?_
  simp only [norm_mul,norm_sub_rev b a]
  have he := mul_le_mul (mul_le_mul (mul_le_mul ha' hp (norm_nonneg _) hr) hb'
    (norm_nonneg _) (by positivity)) hc (norm_nonneg _) (by positivity)
  have hf := mul_le_mul hb' hq (norm_nonneg _) ht
  rw [mul_add _ p]
  refine add_le_add ?_ ?_
  · exact (he.trans (le_mul_of_one_le_right (by positivity) hn)).trans_eq (by ring)
  exact (hf.trans (le_mul_of_one_le_left (by positivity) hr')).trans_eq (by ring)

variable (hu : live G u D) (hv : live G v D)
include hu hv

theorem compare {e : α → ℝ} (ha : A ⊆ D) (hb : B ⊆ D)
    (h : ∀ x ∈ B, ∀ Z ⊆ D, ‖ins G u Z x - ins G v Z x‖ ≤ e x) :
    ‖quotGas G u B A - quotGas G v B A‖ ≤ fee (pay u) B * fee (pay v) B * ∑ x ∈ B, e x := by
  induction B using Finset.induction_on generalizing A with
  | empty => simp [quotGas,hu.valid ha,hv.valid ha]
  | @insert x B hx ih =>
    have hi := mem_insert_self x B
    have hx' := hb hi
    have ha' := (erase_subset x A).trans ha
    have hl : B ⊆ insert x B := subset_insert _ _
    have hs := hl.trans hb
    rw [hu.quotient ha,hv.quotient ha,join _ hx,join _ hx,sum_insert hx]
    refine two_terms (div_ne_zero (hu.valid ha) (hu.valid ha'))
      (div_ne_zero (hv.valid ha) (hv.valid ha')) (hu.single ha hx') (hv.single ha hx')
      (small ..) (hu.bound ha' hs) (small ..) (small ..) (h x hi A ha) ?_
    exact ih ha' hs fun y hy => h y (hl hy)

end Orchard
end Polymer
end Plaquette
