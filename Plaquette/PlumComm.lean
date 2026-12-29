module

public import Plaquette.Plum
import Mathlib.Tactic.Abel

/-! Commutators with a fixed creation operator inside the algebra. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
open Matrix Tensor Mirror
namespace Plum

variable {I : Type} [Fintype I] [DecidableEq I]
  {S : Subalgebra ℝ (Op I)} {X Y : Op I} {i j k : I} {g : ℝ}

def Reach (S : Subalgebra ℝ (Op I)) (i : I) (X : Op I) :=
  Both S (bracket X (create order i))

theorem Reach.held (hi : Held S i) (hx : Both S X) : Reach S i X :=
  (hx.mul hi).sub (Both.mul hi hx)

theorem Reach.comm (h : Commute X (create order i)) : Reach S i X := by
  rw [Reach,bracket,h.eq,sub_self]
  exact Both.zero

theorem Reach.add (hx : Reach S i X) (hy : Reach S i Y) : Reach S i (X+Y) := by
  unfold Reach bracket at *
  rw [add_mul,mul_add,add_sub_add_comm]
  exact hx.add hy

theorem Reach.sub (hx : Reach S i X) (hy : Reach S i Y) : Reach S i (X-Y) := by
  unfold Reach bracket at *
  rw [sub_mul,mul_sub,sub_sub_sub_comm]
  exact hx.sub hy

theorem Reach.fst (h : Reach S i (X+Y)) (hy : Reach S i Y) : Reach S i X := by
  simpa only [add_sub_cancel_right] using h.sub hy

theorem Reach.snd (h : Reach S i (X+Y)) (hx : Reach S i X) : Reach S i Y := by
  simpa only [add_sub_cancel_left] using h.sub hx

theorem Reach.scale (hx : Reach S i X) (a : ℝ) : Reach S i (a • X) := by
  rw [Reach,bracket,smul_mul_assoc,mul_smul_comm,← smul_sub]
  exact Both.scale hx a

theorem Reach.unscale (hg : g ≠ 0) (hx : Reach S i (g • X)) : Reach S i X := by
  simpa only [inv_smul_smul₀ hg] using hx.scale g⁻¹

theorem Reach.sum {J : Type} {s : Finset J} {f : J → Op I}
    (h : ∀ j ∈ s, Reach S i (f j)) : Reach S i (∑ j ∈ s, f j) := by
  rw [Reach,bracket,Finset.sum_mul,Finset.mul_sum,← sum_sub_distrib]
  exact Both.sum h

theorem Reach.pick {J : Type} [Fintype J] {f : J → Op I}
    (h : Reach S i (∑ j, f j)) (k : J)
    (he : ∀ j, j ≠ k → Reach S i (f j)) : Reach S i (f k) := by
  classical
  rw [← add_sum_erase _ _ (mem_univ k)] at h
  exact h.fst (Reach.sum fun j hj => he j (mem_erase.mp hj).1)

theorem Reach.one : Reach S i 1 := Reach.comm (Commute.one_left _)

end Plum
end Plaquette
