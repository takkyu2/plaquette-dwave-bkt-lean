module

public import Plaquette.StemEnds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A short monotone path crosses each periodic seam at most once. -/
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

def count (D : ℕ) (p : Mark n) (c : Bool) :=
  ∑ i ∈ range (D+1), cross c (ray p i,false)

def valueAt (c : Bool) (x : Site n) : ℤ := (coord c x).val

theorem one_step (e : Bond n) (c : Bool) :
    (side n : ℤ)*cross c (e,false) =
      valueAt c e.1 - valueAt c (tip e) + (if e.2=c then 1 else 0) := by
  by_cases he : e.2=c
  · simp only [valueAt,coord_tip,he,↓reduceIte,plus_one_val,cross,true_and,Bool.false_eq_true]
    split <;> simp_all; omega
  simp [valueAt,coord_tip,he,cross]

theorem count_eq (D : ℕ) (p : Mark n) (c : Bool) :
    (side n : ℤ)*count D p c = valueAt c (front D p) - valueAt c (back D p)
      + (if p.1.2=c then D+1 else 0) := by
  induction D with
  | zero => simpa [count,front,back,ray] using one_step p.1 c
  | succ D ih =>
    rw [show count (D+1) p c = count D p c + cross c (ray p (D+1),false) by
          rw [count,count,sum_range_succ],mul_add,ih,one_step,ray_dir]
    rcases extend p D with ⟨h₁,h₂,h₃⟩|⟨h₁,h₂,h₃⟩ <;>
      rw [h₁,h₂,h₃] <;> split <;> omega

theorem count_unit (p : Mark n) (c : Bool) (h : 2*(D+1) ≤ side n) :
    count D p c = 0 ∨ count D p c = 1 := by
  have hl : 0 ≤ valueAt c (front D p) := Int.natCast_nonneg _
  have hu : 0 ≤ valueAt c (back D p) := Int.natCast_nonneg _
  have hl' : valueAt c (front D p) < (side n:ℤ) := Int.ofNat_lt.mpr (ZMod.val_lt _)
  have hu' : valueAt c (back D p) < (side n:ℤ) := Int.ofNat_lt.mpr (ZMod.val_lt _)
  have he := count_eq D p c
  have hm : 0 ≤ (side n:ℤ) := Int.natCast_nonneg _
  by_cases hc : count D p c ≤ -1
  · have := mul_le_mul_of_nonneg_left hc hm
    split at he <;> omega
  by_cases hc' : 2 ≤ count D p c
  · have := mul_le_mul_of_nonneg_left hc' hm
    split at he <;> omega
  omega

end Stem
end Plaquette
