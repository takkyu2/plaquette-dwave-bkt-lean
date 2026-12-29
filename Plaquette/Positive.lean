module

public import Plaquette.Compression
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A fraction-free Schur test. Only integer addition, comparison and
multiplication occur in the executable part of the proof. -/

@[expose] public section
open Matrix Finset

namespace Plaquette
namespace Local

abbrev ZForm (n : ℕ) := Fin n → Fin n → ℤ
abbrev RForm (n : ℕ) := Fin n → Fin n → ℝ

variable {n : ℕ}

def lower (A : ZForm (n+1)) : ZForm n :=
  fun i j => A 0 0 * A i.succ j.succ - A i.succ 0 * A 0 j.succ

def certify : {m : ℕ} → ZForm m → Bool
  | 0, _ => true
  | m+1, A =>
    decide (0 < A 0 0) && allFin (fun i : Fin m => decide (A i.succ 0 = A 0 i.succ)) &&
      certify (lower A)

noncomputable section

def asReal (A : ZForm n) : RForm n := fun i j => (A i j : ℝ)

def schur (A : RForm (n+1)) : RForm n :=
  fun i j => A 0 0 * A i.succ j.succ - A i.succ 0 * A 0 j.succ

theorem schur_cast (A : ZForm (n+1)) : schur (asReal A) = asReal (lower A) := by
  funext i j
  simp [schur,asReal,lower]

theorem schur_id (A : RForm (n+1)) (z : Fin (n+1) → ℝ)
    (h : ∀ i : Fin n, A i.succ 0 = A 0 i.succ) :
    A 0 0 * quad A z =
      (A 0 0 * z 0 + ∑ i : Fin n, A 0 i.succ * z i.succ)^2 +
        quad (schur A) (fun i => z i.succ) := by
  let b := ∑ j : Fin n, A 0 j.succ * z j.succ
  have e (i : Fin n) :
      ∑ j : Fin n, schur A i j * z j.succ =
        A 0 0 * (∑ j : Fin n, A i.succ j.succ * z j.succ) - A i.succ 0 * b := by
    simp only [b,schur,sub_mul,mul_assoc,sum_sub_distrib,Finset.mul_sum]
  have t : ∑ i : Fin n, z i.succ * A i.succ 0 = b :=
    sum_congr rfl fun i _ => by rw [h,mul_comm]
  unfold quad
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ]
  change A 0 0 * (z 0 * (A 0 0 * z 0 + b) + _) = (A 0 0 * z 0 + b)^2 + _
  simp only [e,Fin.sum_univ_succ (n := n),mul_sub,mul_add,sum_add_distrib,sum_sub_distrib,
    ← mul_assoc, ← Finset.sum_mul,t]
  have m (y : Fin n → ℝ) :
      ∑ i, z i.succ * A 0 0 * y i = A 0 0 * ∑ i, z i.succ * y i := by
    rw [Finset.mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [m]
  ring

theorem certified {A : ZForm n} (h : certify A = true) (z : Fin n → ℝ) :
    0 ≤ quad (asReal A) z := by
  induction n with
  | zero => simp [quad]
  | succ n ih =>
    simp only [certify, Bool.and_eq_true,decide_eq_true_eq,allFin_eq] at h
    have hp : 0 < asReal A 0 0 := Int.cast_pos.mpr h.1.1
    apply nonneg_of_mul_nonneg_right _ hp
    rw [schur_id _ _ (fun i => congrArg Int.cast (h.1.2 i)), schur_cast]
    exact add_nonneg (sq_nonneg _) (ih h.2 _)

theorem scale_certified {A : ZForm n} (h : certify A = true)
    {B : RForm n} {a : ℝ} (ha : 0 < a) (e : ∀ i j, asReal A i j = a * B i j)
    (z : Fin n → ℝ) : 0 ≤ quad B z := by
  have hz := certified h z
  apply nonneg_of_mul_nonneg_right _ ha
  suffices quad (asReal A) z = a * quad B z by rwa [← this]
  simp only [quad,e,mul_assoc,Finset.mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

end
end Local
end Plaquette
