module

public import Plaquette.ArborCost
public import Plaquette.ArborRatio
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Delete one bond, then an arbitrary set of boundary bonds, at a fixed cost per bond. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Arbor
open Filter Topology Harmonic Polymer Seed.Coat Coarse.Choices Veil Angular
open scoped Classical ComplexConjugate
variable {n N M D : ℕ} {a t b c r : ℝ} {F H : Errors n} {A B S T : Part n} {x y z : Site n}
  {j k : Current n} {e f : Bond n} {θ : Bond n → ℝ}

open Cable

theorem head_price (ha : Big a) (hn : Bright a N) (t : ℝ) :
    (kernel a N t).re * (1+2*Seed.Coat.leak) ≤ Real.exp (rentSum a) ∧
    1 ≤ Real.exp (rentSum a) * ((kernel a N t).re * (1-2*Seed.Coat.leak)) := by
  have hp := hn.pos t
  have hm := rent_pos a
  have hb := Real.add_one_le_exp (rentSum a)
  have hu := kernel_upper ha N t
  unfold rentSum at *
  constructor
  · unfold Seed.Coat.leak
    linarith [le_abs_self (∑' k, base a k)]
  have hx := hn t
  rw [inv_le_iff_one_le_mul₀ hm] at hx
  have hr := mul_le_mul_of_nonneg_right
    (show 2*rent a ≤ Real.exp (rentSum a) by
      unfold rentSum; linarith [abs_nonneg (∑' k, base a k)]) hp.le
  unfold Seed.Coat.leak rentSum at *
  linarith only [hr,hx]

theorem Costed.erase (h : Costed a F) (ha : Big a) (hn : Bright a N) (θ : Bond n → ℝ)
    (he : e ∈ S) :
    Ratio (rentSum a) (polynomial F θ N S).re (polynomial F θ N (S.erase e)).re := by
  let g := Angular.reduced (coat a F) θ a N
  have hg : Gentle n g := gentle ha (coat_input _ h.1) h.2.1 (even_coat h.2.2 _) hn θ
  have hp := hg.safe (S.erase e)
  have hw := hn.pos (θ e)
  have hh := head_price ha hn (θ e)
  rw [h.as_product hn,h.as_product hn,← mul_prod_erase S (fun e => (kernel a N (θ e)).re) he,
    ← mul_assoc]
  refine Ratio.scale ?_ (prod_pos fun _ _ => hn.pos _).le
  constructor
  · refine (mul_le_mul_of_nonneg_right (above hg he) hw.le).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hh.1 hp.1.le)
    exact le_of_eq (by unfold g;ring)
  refine le_trans (le_mul_of_one_le_left hp.1.le hh.2) ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (below hg he) hw.le) (Real.exp_pos _).le)
  exact le_of_eq (by ring)

theorem Costed.restrict (h : Costed a F) (ha : Big a) (hn : Bright a N) (θ : Bond n → ℝ)
    (hA : A ⊆ S) :
    Ratio (((S.card:ℝ)-A.card)*rentSum a)
      (polynomial F θ N S).re (polynomial F θ N A).re := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hh : S ⊆ A
    · rw [Subset.antisymm hh hA,sub_self,zero_mul]
      exact Ratio.same _
    obtain ⟨e,he,he'⟩ := not_subset.mp hh
    have hx : A ⊆ S.erase e := fun x h => mem_erase.mpr ⟨fun f => he' (f ▸ h),hA h⟩
    have hv := (h.erase ha hn θ he).step (ih _ (erase_ssubset he) hx)
    rw [card_erase_of_mem he,Nat.cast_sub (card_pos.mpr ⟨e,he⟩),Nat.cast_one] at hv
    convert hv using 1
    ring

end Arbor
end Plaquette
