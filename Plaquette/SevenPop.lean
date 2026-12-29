module

public import Plaquette.SevenCharge
public import Plaquette.SevenCover
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! Seven-bit population counts reduced to a small table. Neither the table
nor the implementation of the sparse rows is used as a hypothesis. -/
@[expose] public section
open Finset
namespace Plaquette
namespace Seven

def bits (s : Word) (b : Bool) : Fin 128 :=
  if b then ⟨s.val / 128, Nat.div_lt_iff_lt_mul (by decide) |>.mpr s.isLt⟩
  else ⟨s.val % 128,Nat.mod_lt _ (by decide)⟩

def pop (z : Fin 128) : ℕ := (0xfb5d6cd6cb23d6cb23b238dad6cb23b238dab238da8da691d6cb23b238dab238da8da691b238da8da6918da691691448 >>> (3*z.val)) % 8

def tally (z : Fin 128) (i : ℕ) : ℕ := if z.val.testBit i then 1 else 0

theorem tally_value (z : Fin 128) :
    pop z = tally z 0 + tally z 1 + tally z 2 + tally z 3 + tally z 4 + tally z 5 + tally z 6 := by
  revert z
  decide +kernel

def count (s : Word) (b : Bool) : ℕ := pop (bits s b)

theorem bit_eq (s : Word) (b : Bool) (i : Fin 7) :
    (bits s b).val.testBit i.val = s.val.testBit (slot i b).val := by
  cases b
  · change (s.val % 2^7).testBit i.val = s.val.testBit i.val
    rw [Nat.testBit_mod_two_pow,decide_eq_true i.isLt,Bool.true_and]
  · exact Nat.testBit_div_two_pow (n := 7) s.val i.val

theorem count_eq (s : Word) (b : Bool) : (count s b : ℝ) = nSpin b (occ s) := by
  have g := congrFun (congrFun (full b) (occ s)) (occ s)
  rw [Matrix.diagonal_apply_eq,Matrix.sum_apply] at g
  rw [g]
  have d : count s b = ∑ i : Fin 7, tally (bits s b) i.val := by
    rw [count,tally_value]
    simp [Fin.sum_univ_succ,add_assoc]
  rw [d,Nat.cast_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [tally,bit_eq,number,Matrix.diagonal_apply_eq,mem_occ]
  split <;> norm_num

def inBand (n : ℕ) (s : Word) : Bool := count s false == n && count s true == n

theorem band_iff (n : ℕ) (s : Word) :
    inBand n s = true ↔ nSpin false (occ s) = n ∧ nSpin true (occ s) = n := by
  simp only [inBand,Bool.and_eq_true,beq_iff_eq,← count_eq,Nat.cast_inj]

end Seven
end Plaquette
