module

public import Plaquette.FerryPrice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The cost of translating a selected integer by either sign is uniform in the torus and the cutoff. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Ferry
open scoped Classical
open Filter Topology Polymer Harmonic Seed.Coat Coarse.Choices
variable {n N d m : ℕ} {e f : Bond n} {c : ℤ} {A B : Part n}
  {u v : Current n} {F H : Errors n} {a δ r ε : ℝ} {x y z : Site n} {w w₀ : Winding}

theorem bill_single (he : e ∈ A) (hc : |c| = 1) :
    bill (rate a) A (Pi.single e c) = Real.exp (rate a) := by
  have h : |(c:ℝ)| = 1 := by exact_mod_cast hc
  rw [bill,prod_eq_single_of_mem e he fun f _ hf => by simp [hf,Theta.toll]]
  simp [Theta.toll,h]

theorem box_shift (he : e ∈ A) (hc : |c| = 1) (hu : u ∈ box A N) :
    u - Pi.single e c ∈ box A (N+1) := by
  obtain ⟨h,k⟩ := mem_box.mp hu
  refine mem_box.mpr ⟨minus_on he h c,fun f => ?_⟩
  by_cases hf : f=e
  · subst f
    rw [Pi.sub_apply,Pi.single_eq_same]
    rw [Nat.cast_add,Nat.cast_one]
    exact (abs_sub _ _).trans (add_le_add (k e) hc.le)
  simp [hf];have := k f;omega

theorem merge_cost (hf : Seed.Coat.budget a F) (ha : Big a) (he : e ∈ A) (N : ℕ) :
    ∑ u ∈ box A N, |merge a e F A u| * bill (rate a) A u ≤
      small a ^ A.card * (1 + spare a / small a) := by
  refine le_trans (b:=small a ^ A.card + small a ^ (A.erase e).card * spare a) ?_ ?_
  · refine le_trans ?_ (add_le_add (hf A N) (erased hf ha he N))
    rw [← sum_add_distrib]
    refine sum_le_sum fun u _ => ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (abs_add_le ..) (bill_pos ..).le
  have hc : A.card = (A.erase e).card + 1 := (card_erase_add_one he).symm
  have ht := small_pos ha
  rw [hc,pow_succ]
  exact le_of_eq (by field_simp)

theorem shift_cost (ha : Big a) (he : e ∈ A) (hc : |c| = 1) (N : ℕ) (D : Current n → ℝ) :
    ∑ u ∈ box A N, |D (u - Pi.single e c)| * bill (rate a) A u ≤
      (∑ v ∈ box A (N+1), |D v| * bill (rate a) A v) * Real.exp (rate a) := by
  let p (u : Current n) := u - Pi.single e c
  have hsub : (box A N).image p ⊆ box A (N+1) := by
    intro v hv
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
    exact box_shift he hc hu
  rw [sum_mul]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
    mul_nonneg (mul_nonneg (abs_nonneg _) (bill_pos ..).le) (Real.exp_pos _).le)
  rw [sum_image (by intro u _ v _ h;simpa [p] using h)]
  refine sum_le_sum fun u _ => ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have hh := bill_add (prices ha).1.le A (p u) (Pi.single e c)
  rw [bill_single he hc,show p u + Pi.single e c = u from sub_add_cancel ..] at hh
  exact hh

end Ferry
end Plaquette
