module

public import Plaquette.CoatAxis
public import Plaquette.SplitDifference
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A cutoff on odd-edge components. Its Möbius coefficients vanish on nonempty connected sets smaller than a period. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Veil
open scoped Classical
open Harmonic Polymer Seed.Coat Filter Topology
variable {n : ℕ} {A B T U : Part n} {w : Winding} {e f : Bond n}
  {j k : Current n} {x y : Site n} {p q r a b d : ℝ}

def Clear (A : Part n) := ∀ T ⊆ A, Linked (near n) T → T.card < side n

theorem short (ha : A.card < side n) : Clear A :=
  fun _ ht _ => lt_of_le_of_lt (card_le_card ht) ha

theorem empty_clear (n : ℕ) : Clear (∅ : Part n) := short (by simp [side])

theorem Clear.sub (h : Clear A) (ht : T ⊆ A) : Clear T :=
  fun _ hu => h _ (hu.trans ht)

theorem across (h : Apart (near n) A B) (hs : T ⊆ A∪B) (hl : Polymer.Link (near n) T e f)
    (he : e ∈ A) : f ∈ A := by
  induction hl with
  | step hx hy hp =>
    exact (mem_union.mp (hs hy)).resolve_right (fun hf => h _ he _ hf hp)
  | join _ _ ha hb => exact hb (ha he)

theorem clear_union (h : Apart (near n) A B) : Clear (A∪B) ↔ Clear A ∧ Clear B := by
  refine ⟨fun hh => ⟨hh.sub subset_union_left,hh.sub subset_union_right⟩,?_⟩
  rintro ⟨ha,hb⟩ T hs hl
  obtain ⟨e,he⟩ := hl.1
  rcases mem_union.mp (hs he) with he'|he'
  · exact ha _ (fun _ hf => across h hs (hl.2 _ he _ hf) he') hl
  rw [union_comm] at hs
  exact hb _ (fun _ hf => across h.symm hs (hl.2 _ he _ hf) he') hl

def keep (A : Part n) : ℂ := if Clear A then 1 else 0
def weight (p : ℝ) (A : Part n) := ‖mob keep A‖ * p^A.card

theorem keep_unit (n : ℕ) : keep (∅ : Part n) = 1 := ite_eq_left (empty_clear n)

theorem weight_factor (n : ℕ) (p : ℝ) : Factor (near n) univ (weight p) := by
  refine ⟨by simp [weight,keep_unit],fun A _ B _ h => ?_⟩
  have hp : mob keep (A∪B) = mob keep A * mob keep B := by
    refine Beads.mob_product h.disjoint ?_
    intro U hu V hv
    unfold keep
    rw [clear_union (h.sub hu hv)]
    by_cases hu' : Clear U <;> by_cases hv' : Clear V <;> simp [hu',hv']
  rw [weight,hp,card_union_of_disjoint h.disjoint,norm_mul,pow_add,weight,weight]
  ring

theorem weight_vanish (he : A.Nonempty) (h : A.card < side n) (p : ℝ) : weight p A = 0 := by
  obtain ⟨i,hi⟩ := he
  have hm : mob keep A = mob (fun _ => 1) A :=
    mob_congr fun _ hu => ite_eq_left ((short h).sub hu)
  rw [weight,hm,← insert_erase hi,mob_insert _ (notMem_erase i _),sub_self,norm_zero,zero_mul]

theorem weight_le (hp : 0 ≤ p) (A : Part n) : weight p A ≤ (2*p)^A.card := by
  rw [weight,mul_pow]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg hp _)
  refine le_trans (Beads.mob_le (M:=1) ?_) (mul_one _).le
  intro U _
  unfold keep;split <;> simp

end Veil
end Plaquette
