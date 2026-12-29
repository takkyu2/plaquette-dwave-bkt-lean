module

public import Plaquette.Sparse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! Signed base-2^64 packets with independent input and residual masks.
The arithmetic in a closed test reduces by ordinary kernel primitives. -/
@[expose] public section
open Finset
namespace Plaquette
namespace Forge

def base : ℕ := 18446744073709551616
def scale : ℕ := 274877906944
def offs : ℕ := 2199023255552
def err : ℕ := 16384
def rep (n : ℕ) : ℕ := (base^n-1)/(base-1)

def digit (v i : ℕ) : ℕ := v / base^i % base
def read (v c n i : ℕ) : ℤ := digit v i - (if i < n then (c : ℤ) else 0)
def tower (v c n i : ℕ) : ℤ := (↑(v / base^i) : ℤ) - ↑(c * rep (n-i))
def mask (v c n : ℕ) : Bool := (v &&& ((2*c-1)*rep n) == v)

theorem pos : 0 < base := by decide
theorem rep_zero : rep 0 = 0 := by decide

theorem rep_step (n : ℕ) : rep (n+1) = 1 + base * rep n := by
  have p (k : ℕ) : rep k = ∑ i ∈ range k, base ^ i :=
    (Nat.geomSum_eq (by decide) k).symm
  rw [p,p,sum_range_succ',pow_zero,Finset.mul_sum,add_comm]
  congr 1
  exact sum_congr rfl fun i _ => pow_succ' _ _

theorem peel (v c n i : ℕ) : tower v c n i = read v c n i + base * tower v c n (i+1) := by
  have q : (↑(v / base^i) : ℤ) = digit v i + (base : ℤ) * ↑(v / base^(i+1)) := by
    have g := Nat.mod_add_div (v / base^i) base
    rw [Nat.div_div_eq_div_mul,← pow_succ] at g
    unfold digit
    exact_mod_cast g.symm
  unfold tower read
  rw [q]
  by_cases h : i < n
  · rw [ite_eq_left h,show n - i = n - (i+1) + 1 by omega,rep_step]
    push_cast
    ring
  · simp only [ite_eq_right h,show n-i = 0 by omega,show n-(i+1) = 0 by omega,rep_zero,
      mul_zero,Nat.cast_zero,sub_zero]

theorem const_digit {d n i : ℕ} (hd : d < base) (h : i < n) :
    digit (d * rep n) i = d := by
  induction i generalizing n with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      rw [digit,pow_zero,Nat.div_one,rep_step,mul_add,mul_one,mul_left_comm,
        Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hd]
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [digit,pow_succ',← Nat.div_div_eq_div_mul,rep_step,mul_add,mul_one,
        mul_left_comm,Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt hd,zero_add]
      exact ih (by omega)

theorem masked {v c n i : ℕ} (m : mask v c n = true) (hc : 2*c-1 < base) (hi : i < n) :
    digit v i ≤ 2*c-1 := by
  have h : digit (v &&& ((2*c-1)*rep n)) i =
      (digit v i &&& digit ((2*c-1)*rep n) i) := by
    unfold digit
    rw [show base = 2^64 from rfl,← pow_mul,Nat.and_div_two_pow,Nat.and_mod_two_pow]
  rw [const_digit hc hi,show v &&& ((2*c-1)*rep n) = v from beq_iff_eq.mp m] at h
  exact h.trans_le Nat.and_le_right

theorem mod_digit {v n i : ℕ} (h : i < n) : digit (v % base^n) i = digit v i := by
  unfold digit
  rw [← Nat.mod_mul_right_div_self,← pow_succ,Nat.mod_mod_of_dvd _ (pow_dvd_pow base (show i+1 ≤ n from h)),
    pow_succ,Nat.mod_mul_right_div_self]

end Forge
end Plaquette
