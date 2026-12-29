module

public import Plaquette.HalfDebit
public import Plaquette.Trigger
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The odd occupation event of one eight-mode plaquette, embedded in the global occupation basis. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Odd
open scoped symmDiff

open Tensor Wedge
open scoped Kronecker

def oddBit (a : ℕ) := decide (a % 2 = 1)

theorem bit_parity (m : ℕ) : bit (oddBit m) = (-1:ℝ)^m := by
  induction m with
  | zero => norm_num [bit,oddBit]
  | succ m ih =>
    have hh : oddBit (m+1) = !oddBit m := by apply Bool.eq_iff_iff.mpr; simp [oddBit]; omega
    rw [pow_succ,← ih,hh]
    cases oddBit m <;> norm_num [bit]

def localOdd : Op Local.Orb := event fun s => oddBit s.card

theorem odd_high (l : Local.Levels) : localOdd * Local.high l = localOdd := by
  have h₁ : localOdd * Local.parity = -localOdd := by
    rw [localOdd,event,Local.parity,diagonal_mul_diagonal]
    ext s t
    by_cases h : s = t
    · subst t
      rw [diagonal_apply,Matrix.neg_apply,diagonal_apply,← bit_parity]
      cases oddBit s.card <;> norm_num [bit,test]
    simp [diagonal_apply_ne _ h]
  have h₂ : localOdd * Local.low l = 0 := by
    have h := congrArg (· * Local.low l) h₁
    rw [Matrix.mul_assoc,Local.low_even,neg_mul] at h
    ext i j
    have ht := congrFun (congrFun h i) j
    rw [Matrix.neg_apply] at ht
    rw [Matrix.zero_apply]; linarith
  rw [Local.high,mul_sub,mul_one,h₂,sub_zero]

variable {ι : Type} [Fintype ι] [DecidableEq ι] (v : Local.Orb ↪ ι)

def tally (s : Fock ι) : ℕ := ∑ i : Local.Orb, if v i ∈ s then 1 else 0

theorem tally_join (s : Fock Local.Orb) (u : Fock (Outside v)) :
    tally v ((join (splitModes v)).perm (s,u)) = s.card := by
  have hm (i : Local.Orb) : v i ∈ (join (splitModes v)).perm (s,u) ↔ i ∈ s := by
    change (splitModes v) (Sum.inl i) ∈
      (s.disjSum u).map (splitModes v).toEmbedding ↔ _
    rw [Finset.mem_map_equiv]
    simp
  simp [tally,hm]

theorem localOdd_eq :
    embed v localOdd = event (fun s => oddBit (tally v s)) := by
  let j := join (splitModes v)
  apply j.ext
  rintro ⟨s,u⟩ ⟨t,w⟩
  change j.conjugate (localOdd ⊗ₖ (1 : Op (Outside v))) _ _ = _
  rw [Signed.entry,kronecker_apply,localOdd,event,event,Matrix.one_apply]
  by_cases h : (s,u) = (t,w)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    rw [j.sq]
    simp [j,tally_join]
  rw [diagonal_apply_ne _ (fun he => h (j.perm.injective he))]
  by_cases hs : s = t
  · have hu : u ≠ w := by intro e; exact h (Prod.ext hs e)
    rw [ite_eq_right hu,mul_zero,mul_zero]
  rw [diagonal_apply_ne _ hs,zero_mul,mul_zero]

end Odd
end Plaquette
