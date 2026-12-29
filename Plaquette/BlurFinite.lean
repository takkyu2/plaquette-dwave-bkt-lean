module

public import Plaquette.BlurPeak
public import Plaquette.BlurReflect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! Finite propagation for the lazy walk on any even torus, with a lift to a fixed finite subset of the lattice. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Crystal
namespace Light
open Filter Topology Real

open scoped ComplexConjugate
set_option synthInstance.maxSize 4096
variable {n d : ℕ}

namespace Blur
variable {k : ℕ} {x : ℝ}

open Far
open Crystal (step)

def inBox (k : ℕ) (z : Grid n d) := ∀ i, ∃ r : ℤ, |r| ≤ k ∧ (r : Cycle d) = z i

theorem wider {z : Grid n d} (h : inBox k z) : inBox (k+1) z := by
  intro i
  obtain ⟨r,hr,he⟩ := h i
  exact ⟨r,by omega,he⟩

theorem after_move {z : Grid n d} (a : Fin n) (h : inBox k (step a z)) : inBox (k+1) z := by
  intro i
  by_cases hi : i = a
  · obtain ⟨r,hr,he⟩ := h i
    simp only [step,ite_eq_left hi] at he
    exact ⟨r-1,by rw [abs_le] at hr ⊢; omega,by rw [Int.cast_sub,Int.cast_one,he,add_sub_cancel_right]⟩
  obtain ⟨r,hr,he⟩ := wider h i
  exact ⟨r,hr,by simpa only [step,ite_eq_right hi] using he⟩

theorem before_move {z : Grid n d} (a : Fin n) (h : inBox k (previous a z)) : inBox (k+1) z := by
  intro i
  by_cases hi : i = a
  · obtain ⟨r,hr,he⟩ := h i
    simp only [previous,ite_eq_left hi] at he
    exact ⟨r+1,by rw [abs_le] at hr ⊢; omega,by rw [Int.cast_add,Int.cast_one,he,sub_add_cancel]⟩
  obtain ⟨r,hr,he⟩ := wider h i
  exact ⟨r,hr,by simpa only [previous,ite_eq_right hi] using he⟩

theorem equiv_box {v w : Grid n d} (he : equivOffset v w) : inBox k v ↔ inBox k w := by
  have imp {y z : Grid n d} (hs : equivOffset y z) (hy : inBox k y) : inBox k z := by
    intro i
    obtain ⟨r,hr,heq⟩ := hy i
    rcases hs i with hi|hi
    · exact ⟨r,hr,heq.trans hi⟩
    exact ⟨-r,by rwa [abs_neg],by rw [Int.cast_neg,heq,hi,neg_neg]⟩
  exact ⟨imp he,imp (fun i => (he i).imp Eq.symm (fun h => by rw [h,neg_neg]))⟩

theorem lazy_vanish {f : Grid n d → ℝ} (hf : ∀ z, ¬inBox k z → f z = 0)
    (z : Grid n d) (hz : ¬inBox (k+1) z) : (f z + average f z)/2 = 0 := by
  have h (a : Fin n) : f (step a z) + f (previous a z) = 0 := by
    rw [hf _ (mt (after_move a) hz),hf _ (mt (before_move a) hz),zero_add]
  simp only [hf _ (mt wider hz),average,h,sum_const_zero,zero_div,zero_add]

theorem finite_time [NeZero n] (k : ℕ) (z : Grid n d) (hz : ¬inBox (k+1) z) :
    back (low k) z = 0 := by
  induction k generalizing z with
  | zero =>
    rw [show low 0 = window by funext v; simp [low],back_shift]
    apply lazy_vanish _ z hz
    intro y hy
    exact ite_eq_right fun e => hy fun i => ⟨0,by simp,by simp [e]⟩
  | succ k ih =>
    rw [back_low_step];exact lazy_vanish ih z hz

def region (n k : ℕ) : Finset (Space n) :=
  univ.image (fun w : Fin n → Fin (2*k+1) => fun i => ((w i).val:ℤ)-k)

theorem mem_region (w : Space n) : w ∈ region n k ↔ ∀ i, |w i| ≤ k := by
  simp only [region,mem_image,mem_univ,true_and]
  constructor
  · rintro ⟨u,rfl⟩ i
    have hi := (u i).isLt
    dsimp; rw [abs_le];omega
  intro h
  refine ⟨fun i => ⟨(w i+k).toNat,by have hi := abs_le.mp (h i); omega⟩,?_⟩
  funext i; dsimp; have hi := abs_le.mp (h i); omega

theorem as_embed {z : Grid n d} : inBox k z ↔ ∃ w ∈ region n k, embed d w = z := by
  constructor
  · intro h
    choose r hr he using h
    exact ⟨r,(mem_region r).mpr hr,funext he⟩
  rintro ⟨w,hw,rfl⟩ i
  exact ⟨w i,(mem_region w).mp hw i,rfl⟩

end Blur

end Light
end Crystal
end Plaquette
