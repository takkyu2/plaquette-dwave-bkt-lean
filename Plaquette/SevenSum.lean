module

public import Plaquette.SevenTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! Interval totals combine by addition. The individual reductions stay small. -/
@[expose] public section
open Finset
namespace Plaquette
namespace Seven

def slice (f : Word → ℤ) (a : ℕ) : ℕ → ℤ
  | 0 => 0
  | n+1 => slice f a n + f (word (a+n))

def Interval (f : Word → ℤ) (a b : ℕ) (z : ℤ) : Prop :=
  ∑ i ∈ Ico a b, f (word i) = z

theorem slice_eq (f : Word → ℤ) (a n : ℕ) :
    Interval f a (a+n) (slice f a n) := by
  unfold Interval
  induction n with
  | zero => simp [slice]
  | succ n ih =>
    rw [← Nat.add_assoc,sum_Ico_succ_top (by omega : a ≤ a+n),slice,ih]

theorem from_slice {f : Word → ℤ} {a n : ℕ} {z : ℤ} (h : slice f a n = z) :
    Interval f a (a+n) z := h ▸ slice_eq f a n

theorem Interval.join {f : Word → ℤ} {a b c : ℕ} {z w : ℤ}
    (h : Interval f a b z) (k : Interval f b c w) (l : a ≤ b) (u : b ≤ c) :
    Interval f a c (z+w) := by
  unfold Interval at *
  rw [← h,← k,sum_Ico_consecutive _ l u]

theorem Interval.whole {f : Word → ℤ} {z : ℤ} (h : Interval f 0 16384 z) :
    ∑ s, f s = z := by
  unfold Interval at h
  have e := Fin.sum_univ_eq_sum_range (fun i => f (word i)) 16384
  rw [Nat.Ico_zero_eq_range] at h
  simpa only [word,Nat.mod_eq_of_lt (Fin.isLt _),Fin.eta] using e.trans h

end Seven
end Plaquette
