module

public import Plaquette.PackedRadix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! A row of the lower triangular witness, and a packed lower triangle of its image.
Higher digits of the image are unrestricted, including its sign. -/
@[expose] public section
open Finset
namespace Plaquette
namespace Forge

def header (v h : ℕ) : Bool :=
  (v / base^h == scale + offs) && mask v offs (h+1)

def part (v h k : ℕ) : ℤ := read v offs (h+1) k
def raw (v h : ℕ) : ℤ := (v : ℤ) - ↑(offs * rep (h+1))

theorem small {v h : ℕ} (a : header v h = true) (k : ℕ) :
    (part v h k).natAbs ≤ offs ∧ (h < k → part v h k = 0) := by
  simp only [header,Bool.and_eq_true,beq_iff_eq] at a
  by_cases l : k < h+1
  · have b := masked a.2 (by decide) l
    unfold part read
    rw [ite_eq_left l]
    unfold offs at *
    omega
  · have q : v / base^k ≤ v / base^(h+1) :=
      Nat.div_le_div_left (Nat.pow_le_pow_right pos (by omega)) (pow_pos pos _)
    rw [pow_succ,← Nat.div_div_eq_div_mul,a.1,show (scale+offs)/base = 0 by decide] at q
    simp [part,read,digit,l,Nat.eq_zero_of_le_zero q]

theorem diag {v h : ℕ} (a : header v h = true) : part v h h = scale := by
  simp only [header,Bool.and_eq_true,beq_iff_eq] at a
  unfold part read digit
  rw [a.1,ite_eq_left (Nat.lt_succ_self _)]
  decide

def image (y : ℤ) (h : ℕ) : ℕ :=
  ((y + ↑(err*rep h)) % (↑(base^(h+1)) : ℤ)).toNat

def test (y : ℤ) (h : ℕ) : Bool :=
  let t := image y h
  let d := t / base^h
  mask (t % base^h) err h && decide (1000*scale ≤ d) && decide (d < base/2)

def out (y : ℤ) (h i : ℕ) : ℤ := read (image y h) err h i
def rest (y : ℤ) (h i : ℕ) : ℤ := tower (image y h) err h i +
  (y + ↑(err * rep h)) / ↑(base^(h+1)) * ↑(base^(h+1-i))

theorem origin (y : ℤ) (h : ℕ) : rest y h 0 = y := by
  have p : (↑(base^(h+1)) : ℤ) ≠ 0 :=
    (Nat.cast_pos.mpr (pow_pos pos _)).ne'
  simp only [rest,tower,image,pow_zero,Nat.div_one,Nat.sub_zero,
    Int.toNat_of_nonneg (Int.emod_nonneg _ p)]
  rw [mul_comm _ (↑(base^(h+1)) : ℤ)]
  linarith only [Int.emod_add_mul_ediv (y + ↑(err * rep h)) ↑(base^(h+1))]

theorem step (y : ℤ) (h i : ℕ) (l : i ≤ h) :
    rest y h i = out y h i + (base : ℤ) * rest y h (i+1) := by
  unfold rest out
  rw [peel,show h+1-i = h+1-(i+1)+1 by omega,pow_succ base (h+1-(i+1))]
  simp only [Nat.cast_mul]
  ring

theorem result {y : ℤ} {h i : ℕ} (a : test y h = true) (l : i ≤ h) :
    (out y h i).natAbs ≤ base/2 ∧
    (i < h → (out y h i).natAbs ≤ err) ∧
    (i = h → 274877906944000 ≤ out y h i) := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at a
  unfold out read
  rcases l.eq_or_lt with e|e
  · subst i
    rw [ite_eq_right (lt_irrefl _),digit,Nat.mod_eq_of_lt (a.2.trans (by decide))]
    unfold scale base at *
    omega
  · have m := masked a.1.1 (by decide) e
    rw [mod_digit e] at m
    rw [ite_eq_left e]
    unfold err base at *
    omega

end Forge
end Plaquette
