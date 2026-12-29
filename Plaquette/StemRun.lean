module

public import Plaquette.GraftModels
public import Plaquette.BoughLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Straight marked paths, including both traversals and both signs of the pair charge. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Stem
open Filter Topology Harmonic Seed.Coat Coarse.Choices Polymer Veil Arbor
open scoped Classical
variable {n d D L i : ℕ} {a b r t : ℝ} {x y : Site n} {e f : Bond n}
  {F H : Errors n} {A B S T : Part n} {u v j : Current n}

abbrev Mark (n : ℕ) := Bond n × Bool × Bool
abbrev Group (n : ℕ) := Finset (Mark n)
variable {p q : Mark n} {P Q : Group n}

def next (b : Bool) (e : Bond n) : Bond n :=
  if b then (e.1-step e.2,e.2) else (tip e,e.2)

def ray (p : Mark n) : ℕ → Bond n
  | 0 => p.1
  | i+1 => next p.2.1 (ray p i)

theorem ray_dir (p : Mark n) (i : ℕ) : (ray p i).2 = p.1.2 := by
  induction i with
  | zero => rfl
  | succ i ih => cases h : p.2.1 <;> simp [ray,next,h,ih]

def legs (D : ℕ) (p : Mark n) := (range (D+1)).image (ray p)

theorem anchor (D : ℕ) (p : Mark n) : p.1 ∈ legs D p :=
  mem_image.mpr ⟨0,mem_range.mpr (by omega),rfl⟩

theorem touches (D : ℕ) (p : Mark n) : (legs D p).card ≤ D+1 :=
  card_image_le.trans (card_range _).le

theorem contained : legs D p ⊆ A ↔ ∀ i, i ≤ D → ray p i ∈ A := by
  constructor
  · exact fun h i hi => h (mem_image.mpr ⟨i,mem_range.mpr (by omega),rfl⟩)
  intro h e he
  obtain ⟨i,hi,rfl⟩ := mem_image.mp he
  exact h _ (Nat.le_of_lt_succ (mem_range.mp hi))

def available (D : ℕ) (A : Part n) : Group n :=
  (A ×ˢ (univ : Finset (Bool × Bool))).filter fun p => legs D p ⊆ A

theorem active : p ∈ available D A ↔ legs D p ⊆ A := by
  rw [available,mem_filter]
  exact ⟨And.right,fun h => ⟨mem_product.mpr ⟨h (anchor D p),mem_univ _⟩,h⟩⟩

theorem active_bound (D : ℕ) (A : Part n) : (available D A).card ≤ 4*A.card := by
  refine (card_filter_le ..).trans_eq ?_
  rw [card_product,card_univ,Fintype.card_prod,Fintype.card_bool,mul_comm]

theorem every (D n : ℕ) : available D (univ : Part n) = univ := by
  ext
  rw [active]
  exact iff_of_true (subset_univ _) (mem_univ _)

theorem next_incident (b : Bool) (e : Bond n) : (near n).hit e (next b e) := by
  apply Or.inr
  intro h
  have hh := h _ (Seed.head_seat e) _ (Seed.head_seat _)
  change 2000 < R (e.1-(next b e).1) at hh
  rw [Height.reverse_dist] at hh
  have hl : R ((next b e).1-e.1) ≤ 1 := by
    cases b
    · simpa [next,tip,R_zero] using (R_step (0:Site n) e.2).1
    simpa [next,R_zero] using Height.backward_radius e.1 e.1 e.2
  omega

end Stem
end Plaquette
