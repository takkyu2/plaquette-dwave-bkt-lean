module

public import Plaquette.CrownLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Reserve one list of plates per vertex for all source charges. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Crown
open Filter Topology
variable {t w v u x y r q n γ : ℝ}

open Matrix NormedSpace Tensor
open scoped Matrix.Norms.L2Operator
variable {κ : Type} [Fintype κ] [DecidableEq κ]
  {A C R S Z P Q X Y : Sq κ} {f : Sq κ →ₗ[ℝ] ℝ}

variable {J : Type} [Fintype J] [DecidableEq J] {i j : J}

open Plaquette.Lattice
variable {μ : Sq κ →ₗ[ℝ] ℝ} {a b c d ε : ℝ}

variable {K X Y B U V : Double J} {s z : ℝ} {l p : ℕ}

variable {F G : Finset (Tag J)} {k : ℤ} {i : Tag J}

def Fresh (f : ℕ → Tag J) (p : ℕ) :=
  ∀ ⦃i j⦄, i < p → j < p → f i = f j → i=j

def stash (f : ℕ → Tag J) (n : ℕ) := (range n).image f

omit [Fintype J] in
theorem stash_mem {f : ℕ → Tag J} {n m : ℕ} (hn : n < m) : f n ∈ stash f m :=
  mem_image.mpr ⟨n,mem_range.mpr hn,rfl⟩

omit [Fintype J] in
theorem stash_count (f : ℕ → Tag J) (p : ℕ) : (stash f p).card ≤ p :=
  card_image_le.trans_eq (card_range p)

omit [Fintype J] in
theorem Fresh.absent {f : ℕ → Tag J} (hf : Fresh f p) {n : ℕ} (hn : n < p) :
    f n ∉ stash f n := by
  intro h
  obtain ⟨m,hm,he⟩ := mem_image.mp h
  have hmn := mem_range.mp hm
  exact hmn.ne (hf (hmn.trans hn) hn he)

theorem reserve (i : Tag J) (hp : p ≤ Fintype.card (Tag J)) :
    ∃ f : ℕ → Tag J, f 0=i ∧ Fresh f p := by
  let e := Fintype.equivFin (Tag J)
  let g (n : ℕ) := if h : n < p then e.symm ⟨n,h.trans_le hp⟩ else i
  refine ⟨fun n => Equiv.swap (g 0) i (g n),Equiv.swap_apply_left ..,?_⟩
  intro n m hn hm he
  have hh := (Equiv.swap (g 0) i).injective he
  simp only [g,dite_eq_left hn,dite_eq_left hm,EmbeddingLike.apply_eq_iff_eq,Fin.mk.injEq] at hh
  exact hh

def stack {α : Type} [Monoid α] (W : ℕ → α) : ℕ → α
  | 0 => 1
  | n+1 => stack W n * W n

def upwards (u : ℤ) := decide (0 ≤ u)
theorem upwards_signed (u : ℤ) : (u.natAbs:ℤ) * degree (upwards u) = u := by
  by_cases h : 0 ≤ u
  · simp [upwards,h,degree,abs_of_nonneg]
  simp [upwards,h,degree,abs_of_neg (lt_of_not_ge h)]

def ribbon {α : Type} [Monoid α] (W : ℕ → Bool → α) (j : ℤ) :=
  stack (fun n => W n (upwards j)) j.natAbs

def strings (p : ℕ) := Icc (-(p:ℤ)) (p:ℤ)

theorem mem_strings (u : ℤ) : u ∈ strings p ↔ u.natAbs ≤ p := by
  rw [strings,mem_Icc]; omega

theorem count_strings (p : ℕ) : (strings p).card = 2*p+1 := by
  rw [strings,Int.card_Icc];omega

def inkAt (f : ℕ → Tag J) (n : ℕ) (d : Bool) := tag (f n) (ladder d)

end Crown
end Plaquette
