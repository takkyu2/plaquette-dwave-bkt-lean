module

public import Plaquette.FarCompact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! Bringing a pair to the origin by bond reflections preserves the absolute displacement in each coordinate. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Crystal
namespace Far
open Surface Plaquette.Lattice Time Layer Filter Topology
open Crystal (step)
set_option synthInstance.maxSize 4096
variable {n d : ℕ}

def flipLine (a : Fin n) (b : Cycle d) (x : Grid n d) : Grid n d :=
  fun i => if i = a then 2*b-1-x i else x i

theorem flip_line_twice (a : Fin n) (b : Cycle d) (x : Grid n d) :
    flipLine a b (flipLine a b x) = x := by
  funext i
  by_cases he : i = a <;> simp [flipLine,he]

theorem flip_line_across (a : Fin n) (b : Cycle d) (t : Half a d) :
    flipLine a b (cells a b false t) = cells a b true t := by
  funext i
  by_cases he : i = a
  · subst i; simp [flipLine,cells,cell_ax,Crystal.back,ahead]; ring
  simp only [flipLine,ite_eq_right he,cells,cell_idx _ _ _ he]

theorem turn_at (a : Fin n) (b : Cycle d) (x : Grid n d) :
    Exchange a b (atomAt x) (atomAt (flipLine a b x)) := by
  obtain ⟨⟨u,t⟩,rfl⟩ := (flat a d).symm.surjective x
  obtain ⟨i|i,rfl⟩ := (cycleEq b).surjective u
  · change Exchange _ _ (atomAt (cells a b false (i,t)))
      (atomAt (flipLine a b (cells a b false (i,t))))
    rw [flip_line_across]
    exact (opposite a b (i,t)).exchange
  change Exchange _ _ (atomAt (cells a b true (i,t)))
    (atomAt (flipLine a b (cells a b true (i,t))))
  rw [← flip_line_across,flip_line_twice,flip_line_across]
  exact (opposite a b (i,t)).exchange.swap

def equivOffset (x y : Grid n d) := ∀ i, x i = y i ∨ x i = -y i

theorem bring_home {K : Grid n d → Grid n d → ℝ} (hg : Gram K)
    (hr : Reflections (formOf K)) (x y : Grid n d) :
    ∃ z, K x y = K 0 z ∧ equivOffset (x-y) z := by
  classical
  let P (u : Grid n d) := ∀ v, ∃ z, K u v = K 0 z ∧ equivOffset (u-v) z
  have ht (a : Fin n) (b : Cycle d) (u : Grid n d) (h : P u) : P (flipLine a b u) := by
    intro v
    obtain ⟨z,hz,he⟩ := h (flipLine a b v)
    refine ⟨z,?_,?_⟩
    · have hh := hr.rotate (turn_at a b u) (turn_at a b (flipLine a b v))
      rw [flip_line_twice,hg.entry,hg.entry] at hh
      exact hh.symm.trans hz
    intro i
    by_cases hia : i = a
    · have heq : (flipLine a b u - v) i = -(u-flipLine a b v) i := by
        simp only [Pi.sub_apply,flipLine,ite_eq_left hia]; abel
      rw [heq]
      rcases he i with hi|hi
      · exact Or.inr (congrArg Neg.neg hi)
      exact Or.inl (by rw [hi,neg_neg])
    simpa only [Pi.sub_apply,flipLine,ite_eq_right hia] using he i
  let f (u : Grid n d) : ℝ := if P u then 1 else 0
  have hf (a : Fin n) (u : Grid n d) : f (step a u) = f u := by
    have he : flipLine a (u a+1) u = step a u := by
      funext i
      by_cases hi : i = a
      · subst i; simp [flipLine,step]; ring
      simp [flipLine,step,hi]
    rw [← he]
    exact if_congr ⟨fun h => by simpa only [flip_line_twice] using ht a (u a+1) _ h, ht _ _ _⟩ rfl rfl
  have hz : P 0 := fun v => ⟨v,rfl,fun i => Or.inr (by simp)⟩
  have hx := fixed_dirs f hf x 0
  simp only [f,hz,ite_true,ite_eq_left_iff,zero_ne_one,imp_false,not_not] at hx
  exact hx y

end Far
end Crystal
end Plaquette
