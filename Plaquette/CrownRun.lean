module

public import Plaquette.CrownDraw
public import Plaquette.CrownSample
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A history of distinct individual spin insertions on the double block. -/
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

inductive Run (K : Double J) (r γ : ℝ) :
    ℕ → ℝ → Double J → Finset (Tag J) → ℤ → ℝ → Prop
  | start : Run K r γ 0 0 1 ∅ 0 1
  | free {l : ℕ} {s t : ℝ} {X : Double J} {F : Finset (Tag J)} {k : ℤ} {a : ℝ}
      (h : Run K r γ l s X F k a) (ht : 0 ≤ t) :
      Run K r γ l (s+t) (X*waitFor K t) F k a
  | mark {l : ℕ} {s : ℝ} {X : Double J} {F : Finset (Tag J)} {k : ℤ} {a : ℝ}
      {i : Tag J} (h : Run K r γ l s X F k a) (hi : i ∉ F) (A : Note) :
      Run K r γ (l+1) s (X*tag i A.ink) (insert i F) (k + A.charge) (a*A.sample r γ)

namespace Run

theorem card (h : Run K r γ l s X F k a) : F.card = l := by
  induction h with
  | start => simp
  | free _ _ ih => exact ih
  | mark _ hi _ ih => rw [card_insert_of_notMem hi,ih]

theorem charge (h : Run K r γ l s X F k a) : |k| ≤ l := by
  induction h with
  | start => simp
  | free _ _ ih => exact ih
  | mark _ hi A ih =>
    rw [Nat.cast_add,Nat.cast_one]
    exact (abs_add_le ..).trans (add_le_add ih A.charge_abs)

theorem sample (h : Run K r γ l s X F k a) (ht : Setting t q w r γ) : |a| ≤ 1 := by
  induction h with
  | start => simp
  | free _ _ ih => exact ih
  | mark _ hi A ih =>
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (A.sample_abs ht)).trans ih

theorem path [Nonempty J] (h : Run K r γ l s X F k a) : Path K s X := by
  induction h with
  | start => exact .mark (by simp)
  | free _ ht ih => exact ih.cat (.free ht)
  | mark _ _ A ih => exact (ih.cat (.mark ((tag_norm ..).trans A.norm))).cast (add_zero _)

theorem fixed (h : Run (engine J t q γ) r γ l s X F k a) : Fixed F X := by
  induction h with
  | start => exact .one _
  | free _ ht ih => exact ih.mul (.wait _ _ _ _ _)
  | mark _ hi _ ih => exact (ih.weaken (subset_insert ..)).mul (.tagged (mem_insert_self ..) _)

theorem prepend_free (h : Run K r γ l s X F k a) (hu : 0 ≤ u) :
    Run K r γ l (u+s) (waitFor K u * X) F k a := by
  induction h with
  | start => simpa using (Run.start (K:=K) (r:=r) (γ:=γ)).free hu
  | free _ ht ih => rw [← Matrix.mul_assoc,← add_assoc];exact ih.free ht
  | mark _ hi A ih => rw [← Matrix.mul_assoc];exact ih.mark hi A

theorem prepend (h : Run K r γ l s X F k a) (hi : i ∉ F) (A : Note) :
    Run K r γ (l+1) s (tag i A.ink * X) (insert i F) (A.charge+k) (A.sample r γ * a) := by
  induction h with
  | start =>
    simpa using (Run.start (K:=K) (r:=r) (γ:=γ)).mark hi A
  | free _ ht ih => rw [← Matrix.mul_assoc];exact (ih hi).free ht
  | @mark l s X F k a j h hj B ih =>
    simp only [mem_insert,not_or] at hi
    rw [← Matrix.mul_assoc,insert_comm,← add_assoc,← mul_assoc]
    exact (ih hi.2).mark (by simp [hj,Ne.symm hi.1]) B

end Run

end Crown
end Plaquette
