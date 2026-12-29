module

public import Plaquette.CAR
public import Mathlib.Data.Nat.BitIndices
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! An exact certificate checker for sparse integer linear forms.
Base-B evaluation is injective under a proved l¹ bound, even with negative
coefficients, repeated terms and arbitrary ordering of the input. -/

@[expose] public section

open Finset
namespace Plaquette
namespace Sparse

abbrev Row (m : ℕ) := List (Fin m × ℤ)
variable {m : ℕ}

def base : ℕ := 1048576

def pack : Row m → ℤ
  | [] => 0
  | (i,z) :: r => z * (↑(base ^ i.val) : ℤ) + pack r

def weight : Row m → ℕ
  | [] => 0
  | (_,z) :: r => z.natAbs + weight r

def coeff (i : ℕ) : Row m → ℤ
  | [] => 0
  | (j,z) :: r => (if j.val = i then z else 0) + coeff i r

def tail (i : ℕ) : Row m → ℤ
  | [] => 0
  | (j,z) :: r =>
    (if i ≤ j.val then z * (↑(base ^ (j.val-i)) : ℤ) else 0) + tail i r

def check (a b : Row m) : Bool :=
  decide (weight a + weight b < base) && decide (pack a = pack b)

theorem coeff_le (i : ℕ) (r : Row m) : (coeff i r).natAbs ≤ weight r := by
  induction r with
  | nil => simp [coeff,weight]
  | cons a r ih =>
    rcases a with ⟨j,z⟩
    rw [coeff,weight]
    split <;> omega

theorem tail_zero (r : Row m) : tail 0 r = pack r := by
  induction r with
  | nil => rfl
  | cons a r ih => rcases a with ⟨j,z⟩; simp [tail,pack,ih]

theorem tail_succ (i : ℕ) (r : Row m) :
    tail i r = coeff i r + base * tail (i+1) r := by
  induction r with
  | nil => simp [tail,coeff]
  | cons a r ih =>
    rcases a with ⟨j,z⟩
    rw [tail,coeff,tail,ih]
    rcases lt_trichotomy j.val i with h | h | h
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      ring
    · simp [h]; ring
    · rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
        show j.val-i = j.val-(i+1)+1 by omega,pow_succ,Nat.cast_mul]
      ring

theorem digit {a b : Row m} (h : check a b = true) (i : ℕ) :
    coeff i a = coeff i b := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
  have hsum := h.1
  have advance (j : ℕ) (e : tail j a = tail j b) :
      coeff j a = coeff j b ∧ tail (j+1) a = tail (j+1) b := by
    rw [tail_succ j a,tail_succ j b] at e
    have h₁ := coeff_le j a
    have h₂ := coeff_le j b
    norm_num [base] at e hsum
    rcases lt_trichotomy (tail (j+1) a) (tail (j+1) b) with l|l|l <;> omega
  refine (advance i ?_).1
  induction i with
  | zero => rw [tail_zero,tail_zero,h.2]
  | succ j ih => exact (advance j ih).2

def atom (j : Fin m) : Row m := [(j,1)]

def scale (z : ℤ) (r : Row m) : Row m := r.map (fun p => (p.1,z*p.2))

def subst {k : ℕ} (r : Row m) (f : Fin m → Row k) : Row k :=
  r.flatMap (fun p => scale p.2 (f p.1))

noncomputable section

def run (r : Row m) (x : Fin m → ℝ) : ℝ := (r.map fun p => (p.2 : ℝ) * x p.1).sum

theorem run_cons (j : Fin m) (z : ℤ) (r : Row m) (x : Fin m → ℝ) :
    run ((j,z)::r) x = z * x j + run r x := by simp [run]

@[simp] theorem run_nil (x : Fin m → ℝ) : run [] x = 0 := rfl

@[simp] theorem run_atom (i : Fin m) (x : Fin m → ℝ) : run (atom i) x = x i := by
  simp [atom,run]

@[simp] theorem run_append (a b : Row m) (x : Fin m → ℝ) :
    run (a ++ b) x = run a x + run b x := by simp [run]

@[simp] theorem run_scale (z : ℤ) (a : Row m) (x : Fin m → ℝ) :
    run (scale z a) x = z * run a x := by
  induction a with
  | nil => simp [scale]
  | cons a r ih =>
    rcases a with ⟨j,w⟩
    rw [show scale z ((j,w)::r) = (j,z*w)::scale z r from rfl,run_cons,ih,run_cons]
    push_cast
    ring

@[simp] theorem run_subst {k : ℕ} (a : Row m) (f : Fin m → Row k) (x : Fin k → ℝ) :
    run (subst a f) x = run a (fun j => run (f j) x) := by
  induction a with
  | nil => rfl
  | cons a r ih =>
    rcases a with ⟨j,w⟩
    rw [show subst ((j,w)::r) f = scale w (f j) ++ subst r f from rfl,
      run_append,run_scale,ih,run_cons]

theorem run_eq (r : Row m) (x : Fin m → ℝ) :
    run r x = ∑ j, (coeff j.val r : ℝ) * x j := by
  induction r with
  | nil => simp [coeff]
  | cons a r ih =>
    rcases a with ⟨i,z⟩
    rw [run_cons,ih]
    simp only [coeff,Int.cast_add,add_mul,sum_add_distrib,Fin.val_inj,apply_ite
      (Int.cast : ℤ → ℝ), Int.cast_zero,ite_mul,zero_mul,sum_ite_eq,mem_univ,ite_true]

theorem run_check {a b : Row m} (h : check a b = true) (x : Fin m → ℝ) :
    run a x = run b x := by
  rw [run_eq,run_eq]
  exact sum_congr rfl fun _ _ => by rw [digit h]

theorem run_add (r : Row m) (x y : Fin m → ℝ) :
    run r (x+y) = run r x + run r y := by
  simp only [run_eq, Pi.add_apply,mul_add,sum_add_distrib]

theorem run_smul (r : Row m) (z : ℝ) (x : Fin m → ℝ) :
    run r (z • x) = z * run r x := by
  simp only [run_eq, Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_left_comm]

end
end Sparse
end Plaquette
