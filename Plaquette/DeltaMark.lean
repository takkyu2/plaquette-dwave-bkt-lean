module

public import Plaquette.DeltaTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Multiplication by a bounded function of total number respects both the seam law and every cell parity. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Bank
open Matrix NormedSpace Harmonic Filter Topology Tensor
open scoped Matrix.Norms.Operator
variable {ι : Type} [DecidableEq ι] [Fintype ι]
  {n j k : ℕ} {P I E : Type} [Fintype P] [DecidableEq P] [Fintype I] [Fintype E]

open Track Cloud
open Flux hiding angle
set_option synthInstance.maxSize 4096
variable (c : Cell P I E) (β : ℝ) (X : Op (Mode n P)) (w : Winding)
  (s : AnglesR) (t : ℝ)

omit [Fintype ι] in
theorem identity (b : Option ℕ) : block b (1:Op ι) = 1 := by
  ext i j
  by_cases h : i=j
  · subst j; simp [block]
  simp [block,h,show i.val ≠ j.val from mt Subtype.ext h]

theorem placed_all (hx : Visible X) :
    ∃ p, ∀ j ∈ counts (Mode n P), placed c (some j) β (block (some j) X) p := by
  rcases hx with rfl|⟨u,v,x,y,rfl⟩
  · exact ⟨0,fun j hj => by rw [identity];exact placed_one _ _ _ (charge_ok hj)⟩
  exact ⟨_,fun j hj => placed_pair _ _ _ (charge_ok hj) u v x y⟩

theorem placed_marked (hx : Visible X) (f : ℕ → ℝ) :
    ∃ p, placed c none β (marked X f) p := by
  obtain ⟨p,hp⟩ := placed_all c β X hx
  refine ⟨p,fun a ha i => ?_⟩
  by_contra he
  apply ha
  rw [by_count]
  refine sum_eq_zero fun j hj => ?_
  rw [not_ne_iff.mp (mt (fun hn => hp j hj a hn i) he),mul_zero]

open Square
variable {r m : ℕ}

theorem marked_test {Y : Op (Mode n (Orb r m))}
    (hy : Visible Y) {f : ℕ → ℝ} (hf : ∀ j, |f j| ≤ 1) :
    Odd.Test (marked Y f) := by
  have hh : Odd.Test (block none Y) := by
    rcases hy with rfl|⟨u,v,x,y,rfl⟩
    · rw [identity]; exact Odd.test_id
    exact Odd.test_pair u v x y
  have hb (i j : RealIndex n r m) :
      |marked Y f i j| ≤ |block none Y i j| := by
    rw [marked,diagonal_mul,abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hf _)
  refine ⟨⟨fun i => (sum_le_sum (fun j _ => hb i j)).trans (hh.bound.1 i),
    fun i => (sum_le_sum (fun j _ => hb j i)).trans (hh.bound.2 i)⟩,
    fun i j h => hh.keep i j ?_⟩
  rw [marked,diagonal_mul] at h
  exact right_ne_zero_of_mul h

end Bank
end Plaquette
