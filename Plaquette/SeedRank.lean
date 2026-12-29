module

public import Plaquette.SumPrice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Isolate the one-letter contribution of degree one, with an exact expression before projection. -/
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
variable {z : ℝ} {e : α → ℕ} {C : Finset (Finset α)} {f : α → ℝ} {t : ℕ}


def top (e : α → ℕ) (E : Finset α) := E.filter fun i => e i = 1

def rest (L : α → Label n) (E : Finset α) (e : α → ℕ) :=
  (bunch L E).filter fun A => 2 ≤ ∑ i ∈ A, e i

def first (s : ℝ) (L : α → Label n) (E : Finset α) (W : α → Word n) (c : α → ℂ) (e : α → ℕ) :=
  press L (fun i => c i • letter s 0 0 (W i)) (top e E)

def second (s : ℝ) (H : Contact α) (L : α → Label n) (E : Finset α) (W : α → Word n)
    (c : α → ℂ) (e : α → ℕ) :=
  press (region L) (block s 0 0 H W c) (rest L E e)

theorem rank_lower (he : ∀ i ∈ E, 1 ≤ e i) (ha : A ∈ bunch L E) :
    1 ≤ ∑ i ∈ A, e i ∧ A.card ≤ ∑ i ∈ A, e i := by
  obtain ⟨ht,hg⟩ := mem_zones.mp ha
  have h₁ : A.card ≤ ∑ i ∈ A, e i := by
    simpa using sum_le_sum (s:=A) (fun i hi => he i (ht hi))
  exact ⟨(Nat.succ_le_iff.mpr (card_pos.mpr hg.1)).trans h₁,h₁⟩

theorem split_feed (he : ∀ i ∈ E, 1 ≤ e i) (s : ℝ) (H : Contact α) (L : α → Label n)
    (W : α → Word n) (c : α → ℂ) :
    feed s 0 0 H L E W c = first s L E W c e + second s H L E W c e := by
  funext X
  have id₀ : (rest L E e).filter (fun A => region L A = X) =
      ((bunch L E).filter (fun A => region L A = X)).filter
        (fun A => 2 ≤ ∑ i ∈ A, e i) := by
    ext A
    simp [rest,and_comm,and_left_comm]
  rw [Pi.add_apply,feed,first,second,press,press,press,id₀]
  rw [← sum_filter_add_sum_filter_not _ (fun A => 2 ≤ ∑ i ∈ A, e i)
    (block s 0 0 H W c),add_comm]
  congr 1
  symm
  refine sum_bij (fun i _ => {i}) ?_ ?_ ?_ ?_
  · intro i hi
    obtain ⟨hi,hx⟩ := mem_filter.mp hi
    obtain ⟨hi,he⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_zones.mpr
      ⟨singleton_subset_iff.mpr hi,Linked.single ..⟩,by simp [region,hx]⟩,by simp [he]⟩
  · intro i _ l _ h; simpa using h
  · intro A ha
    obtain ⟨ha,h₂⟩ := mem_filter.mp ha
    obtain ⟨ha,hx⟩ := mem_filter.mp ha
    have hh := rank_lower he ha
    have h₁ := card_pos.mpr (mem_zones.mp ha).2.1
    obtain ⟨i,rfl⟩ := card_eq_one.mp (show A.card = 1 by omega)
    have hm := singleton_subset_iff.mp (mem_zones.mp ha).1
    refine ⟨i,mem_filter.mpr ⟨mem_filter.mpr ⟨hm,?_⟩,by simpa [region] using hx⟩,rfl⟩
    simpa using (show ∑ l ∈ ({i} : Finset α), e l = 1 by omega)
  intro i _
  simp [block,term,Fits]

end Seed
end Plaquette
