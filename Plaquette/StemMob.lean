module

public import Plaquette.StemPatch
public import Plaquette.SplitDifference
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Forcing a finite set in a Möbius difference leaves a sum over only that set. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Stem
open Filter Topology Harmonic Seed.Coat Coarse.Choices Polymer Veil Arbor
open scoped Classical
variable {n d D L i : ℕ} {a b r t : ℝ} {x y : Site n} {e f : Bond n}
  {F H : Errors n} {A B S T : Part n} {u v j : Current n}

variable {p q : Mark n} {P Q : Group n}

open Beads
theorem required (f : Part n → ℂ) (hs : S ⊆ A) :
    mob (fun B => if S ⊆ B then f B else 0) A =
      ∑ T ∈ S.powerset, mob f ((A \ S) ∪ T) := by
  have hd : Disjoint (A \ S) S := disjoint_sdiff.symm
  have he := mob_split hd (fun B => if S ⊆ B then f B else 0)
  rw [sdiff_union_of_subset hs] at he
  rw [he,mob_union f hd]
  refine mob_congr fun B hB => ?_
  rw [mob,sum_eq_single_of_mem S (mem_powerset_self S)]
  · simp
  intro T hT h
  have hx : ¬ S ⊆ B ∪ T := by
    intro h'
    apply h
    exact Subset.antisymm (mem_powerset.mp hT)
      (fun e he => (mem_union.mp (h' he)).resolve_left (fun ha => (mem_sdiff.mp (hB ha)).2 he))
  rw [ite_eq_right hx,mul_zero]

def edgeBase (a : ℝ) (u : Current n) := fun e => (pairBase a (u e):ℂ)

def marked (a : ℝ) (F : Errors n) (A : Part n) (u : Current n) (S : Part n) : ℂ :=
  mob (fun B => if S ⊆ B then Beads.pad (edgeBase a u) (Cable.slice F u) A B else 0) A

theorem pad_mob (a : ℝ) (F : Errors n) (u : Current n) (h : B ⊆ A) :
    mob (Beads.pad (edgeBase a u) (Cable.slice F u) A) B =
      (Cable.coat a F B u:ℂ) * ∏ e ∈ A \ B, edgeBase a u e := by
  rw [Cable.coat_eq,correction,← mob_mul]
  exact mob_congr fun _ h' => pad_nested h h'

theorem marked_eq (a : ℝ) (F : Errors n) (u : Current n) (hs : S ⊆ A) :
    marked a F A u S =
      ∑ T ∈ S.powerset, (Cable.coat a F ((A \ S) ∪ T) u:ℂ) *
        ∏ e ∈ A \ ((A \ S) ∪ T), edgeBase a u e := by
  rw [marked,required _ hs]
  exact sum_congr rfl fun _ h => pad_mob a F u
    (union_subset sdiff_subset ((mem_powerset.mp h).trans hs))

end Stem
end Plaquette
