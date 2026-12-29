module

public import Plaquette.CircuitTrack
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Two independent gases give a product in any commutative semiring, including the group algebra of microscopic choices. -/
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

open Coarse.Choices
variable {α β : Type} {a z : ℝ} {U : Finset ℤ} {T : ℝ → ℝ}
  {S : Set ℝ} {i : ℕ} {l : Bool} {π₀ : Picture n}

variable {R : Type} [CommSemiring R] {H : Contact α} {K : Contact β}
    {A E : Finset α} {B D : Finset β}

theorem split_fits :
    Fits (parallel H K) (A.disjSum B) ↔ Fits H A ∧ Fits K B := by
  constructor
  · intro h
    exact ⟨fun i hi j hj e => Sum.inl.inj (h (.inl i) (by simp [hi]) (.inl j) (by simp [hj]) e),
      fun i hi j hj e => Sum.inr.inj (h (.inr i) (by simp [hi]) (.inr j) (by simp [hj]) e)⟩
  rintro ⟨ha,hb⟩ (i|i) hi (j|j) hj e
  · exact congrArg Sum.inl (ha i (by simpa using hi) j (by simpa using hj) e)
  · exact False.elim e
  · exact False.elim e
  exact congrArg Sum.inr (hb i (by simpa using hi) j (by simpa using hj) e)

theorem split_term (H : Contact α) (K : Contact β) (A : Finset α) (B : Finset β)
    (u : α ⊕ β → R) :
    term (parallel H K) u (A.disjSum B) =
    term H (fun i => u (.inl i)) A * term K (fun i => u (.inr i)) B := by
  by_cases h : Fits H A <;> by_cases k : Fits K B <;>
    simp [term,split_fits,h,k,prod_disjSum]

theorem split_gas (H : Contact α) (K : Contact β) (E : Finset α) (D : Finset β)
    (u : α ⊕ β → R) :
    gas (parallel H K) u (E.disjSum D) =
    gas H (fun i => u (.inl i)) E * gas K (fun i => u (.inr i)) D := by
  rw [gas,gas,gas]
  symm
  refine Eq.trans (b:=∑ x ∈ E.powerset ×ˢ D.powerset,
    term H (fun i => u (.inl i)) x.1 * term K (fun i => u (.inr i)) x.2)
      (by rw [sum_product,sum_mul_sum]) ?_
  refine sum_bij (fun x _ => x.1.disjSum x.2) ?_ ?_ ?_ ?_
  · rintro ⟨A,B⟩ h
    obtain ⟨ha,hb⟩ := mem_product.mp h
    apply mem_powerset.mpr
    rintro (i|j) hi
    · simpa using (mem_powerset.mp ha (show i ∈ A by simpa using hi))
    simpa using (mem_powerset.mp hb (show j ∈ B by simpa using hi))
  · exact fun _ _ _ _ h => Prod.ext (disjSum_inj.mp h).1 (disjSum_inj.mp h).2
  · intro A ha
    refine ⟨(A.toLeft,A.toRight),mem_product.mpr ⟨mem_powerset.mpr ?_,mem_powerset.mpr ?_⟩,
      toLeft_disjSum_toRight⟩
    · intro i hi
      simpa using (mem_powerset.mp ha (show Sum.inl i ∈ A by simpa using hi))
    intro j hj
    simpa using (mem_powerset.mp ha (show Sum.inr j ∈ A by simpa using hj))
  exact fun _ _ => (split_term ..).symm

end Seed
end Plaquette
