module

public import Plaquette.SeedPath
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A compatible selection may add real currents, but uses at most one Poisson harmonic at each point. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Seed
open scoped Classical
open Matrix Finset Test Polymer Coarse
open Height hiding flat
variable {n j k : ℕ} {X Y : Label n} {o x y : Site n} {s h b p q r : ℝ}
    {I J : Flow n} {ψ φ : Face n} {m : Site n → ℤ}

variable {α : Type} {A B E : Finset α} {H : Contact α}
    {L : α → Label n} {W : α → Word n} {c u : α → ℂ} {D : Coarse.Background n}
    {d : α → ℝ}

def Exclusive (H : Contact α) (E : Finset α) (W : α → Word n) :=
  ∀ i ∈ E, ∀ l ∈ E, ∀ x, (W i).2 x ≠ 0 → (W l).2 x ≠ 0 → H.hit i l

theorem weight_add (I J : Flow n) : weight (I+J) ≤ weight I + weight J := by
  simp only [weight,mass,← sum_add_distrib,Pi.add_apply]
  exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => abs_add_le ..

theorem bill_add {v w : Word n} (s : ℝ)
    (he : ∀ x, v.2 x ≠ 0 → w.2 x = 0) : bill s (v+w) ≤ bill s v + bill s w := by
  have hm : mass (Jacobi.z (v+w).2) = mass (Jacobi.z v.2) + mass (Jacobi.z w.2) := by
    rw [mass,mass,mass,← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : v.2 x = 0
    · simp [Jacobi.z,hx]
    simp [Jacobi.z,he x hx]
  rw [bill,bill,bill,hm,Prod.fst_add]
  linarith [mul_le_mul_of_nonneg_left (weight_add v.1 w.1) (by positivity : 0 ≤ 34/100/s^2)]

theorem Exclusive.bound (g : Exclusive H E W) (ha : A ⊆ E) (hh : Fits H A) (s : ℝ) :
    fee s (∑ i ∈ A, W i) ≤ ∏ i ∈ A, fee s (W i) := by
  unfold fee
  rw [← Real.exp_sum,Real.exp_le_exp]
  induction A using Finset.induction_on with
  | empty => simp [bill,weight,mass,Jacobi.z]
  | @insert i A hi ih =>
    obtain ⟨hf,he⟩ := (fits_insert hi).mp hh
    have hx := (insert_subset_iff.mp ha).2
    rw [sum_insert hi,sum_insert hi]
    refine (bill_add s ?_).trans (add_le_add le_rfl (ih hx hf))
    intro x h
    rw [Prod.snd_sum,Finset.sum_apply]
    exact sum_eq_zero fun l hl => by_contra fun hk =>
      he l hl (g i (ha (mem_insert_self ..)) l (hx hl) x h hk)

end Seed
end Plaquette
