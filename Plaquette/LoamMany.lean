module

public import Plaquette.LoamLink
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Propagation through sums and through products on disjoint patches. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Coarse
open scoped Classical
open Polymer Test Matrix
open Height hiding flat
namespace Loam

variable {n j k d : ℕ} {X Y : Label n} {o x y : Site n} {P Q : Packet n}
  {s h b r M N ε δ t : ℝ} {I : Flow n} {φ ψ : Face n} {U : Test.Z n}
  {T : Tagged n → ℂ} {D : Background n} {G : Batch n} {v : State n}


namespace Link
variable {α : Type} {A : Finset α} {p q : α → Packet n} {X₀ : α → Label n}

theorem sum (g : ∀ i ∈ A, Link s h t ε j X (p i) (q i) M) :
    Link s h t ε j X (∑ i ∈ A, p i) (∑ i ∈ A, q i) (A.card*M) := by
  induction A using Finset.induction_on with
  | empty => simpa using Link.zero s h t ε j X
  | @insert i A hi ih =>
    rw [sum_insert hi,sum_insert hi,card_insert_of_notMem hi,Nat.cast_succ,add_mul,one_mul,add_comm (_*M)]
    exact (g i (mem_insert_self ..)).add (ih (fun j hj => g j (mem_insert_of_mem hj)))

theorem prod (hε : 0 ≤ ε) (g : ∀ x ∈ A, Link s h t ε j (X₀ x) (p x) (q x) M)
    (he : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → Far (apart j) (X₀ x) (X₀ y)) :
    Link s h t ε j (region X₀ A) (∏ x ∈ A, p x) (∏ x ∈ A, q x) ((2*M)^A.card) := by
  induction A using Finset.induction_on with
  | empty => simpa using Link.unit hε s h t j (∅:Label n)
  | @insert x A hx ih =>
    have hi := mem_insert_self x A
    have hu : ∀ z ∈ A, z ∈ insert x A := fun _ hz => mem_insert_of_mem hz
    have hk := ih (fun z hz => g z (hu z hz))
      (fun _ ha _ hb => he _ (hu _ ha) _ (hu _ hb))
    have hf : Far (apart j) (X₀ x) (region X₀ A) := by
      intro a ha b hb
      obtain ⟨y,hy,hb⟩ := mem_region.mp hb
      exact he x hi y (hu y hy) (fun e => hx (e ▸ hy)) _ ha _ hb
    rw [show region X₀ (insert x A) = X₀ x ∪ region X₀ A by simp [region],
      prod_insert hx,prod_insert hx,card_insert_of_notMem hx,pow_succ']
    exact (g x hi).times hk hf

end Link

end Loam
end Coarse
end Plaquette
