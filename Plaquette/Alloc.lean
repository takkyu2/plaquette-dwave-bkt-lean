module

public import Plaquette.BellFixed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Integer arrays on selected bonds. Values off the selected set are zero, including on empty supports. -/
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

namespace Coat
open Pool Coarse.Choices Harmonic Filter Topology
variable {a z t l d ε : ℝ} {i N M : ℕ} {w : Winding} {π₀ : Picture n}

variable {α : Type} [Fintype α] [DecidableEq α] {A B : Finset α} {u v : α → ℤ}

def box (A : Finset α) (N : ℕ) :=
  Fintype.piFinset fun x => if x ∈ A then Theta.band N else {0}

def cut (A : Finset α) (u : α → ℤ) (x : α) := if x ∈ A then u x else 0

def On (A : Finset α) (u : α → ℤ) := ∀ x ∉ A, u x = 0

@[simp] theorem mem_box : u ∈ box A N ↔ On A u ∧ ∀ x, |u x| ≤ (N:ℤ) := by
  rw [box,Fintype.mem_piFinset]
  constructor
  · intro h
    have he (x) (hx : x ∉ A) : u x = 0 := by simpa [hx] using h x
    refine ⟨he,fun x => ?_⟩
    by_cases hx : x ∈ A
    · simpa [hx] using h x
    simp [he x hx]
  rintro ⟨h,k⟩ x
  by_cases hx : x ∈ A
  · simp [hx,k]
  simp [hx,h x hx]

@[simp] theorem box_empty (α : Type) [Fintype α] [DecidableEq α] (N : ℕ) :
    box (∅:Finset α) N = {0} := by
  ext u
  rw [mem_box,mem_singleton]
  exact ⟨fun h => funext fun x => h.1 x (notMem_empty _),
    by rintro rfl; simp [On]⟩

omit [Fintype α] in
@[simp] theorem cut_on (A : Finset α) (u : α → ℤ) : On A (cut A u) :=
  fun _ hx => ite_eq_right hx

omit [Fintype α] in
theorem On.cut (h : On A u) : Coat.cut A u = u := by
  funext x
  by_cases hx : x ∈ A <;> simp [Coat.cut,hx]
  exact (h x hx).symm

theorem cut_box (A B : Finset α) (h : u ∈ box B N) : cut A u ∈ box A N := by
  refine mem_box.mpr ⟨cut_on A u,fun x => ?_⟩
  by_cases hx : x ∈ A <;> simp [cut,hx,(mem_box.mp h).2]

omit [Fintype α] in
theorem cut_pair (h : Disjoint A B) (hu : On A u) (hv : On B v) :
    cut A (u+v) = u ∧ cut B (u+v) = v := by
  constructor
  · funext x
    by_cases hx : x ∈ A
    · simp [cut,hx,hv x (disjoint_left.mp h hx)]
    simp [cut,hx,hu x hx]
  funext x
  by_cases hx : x ∈ B
  · simp [cut,hx,hu x (disjoint_left.mp h.symm hx)]
  simp [cut,hx,hv x hx]

omit [Fintype α] in
theorem cut_union (h : Disjoint A B) (hu : On (A∪B) u) :
    cut A u + cut B u = u := by
  funext x
  by_cases hx : x ∈ A
  · simp [cut,hx,disjoint_left.mp h hx]
  by_cases hy : x ∈ B
  · simp [cut,hx,hy]
  simp [cut,hx,hy,hu x (by simp [hx,hy])]

end Coat

end Seed
end Plaquette
