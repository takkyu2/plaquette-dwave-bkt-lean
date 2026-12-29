module

public import Plaquette.Reflected
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Even periods, oriented links and bond-centered reflections. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Crystal
variable {d : ℕ}

abbrev Cycle (d : ℕ) := ZMod (2*(d+1))

def tone (x : Cycle d) := (-1:ℝ)^x.val

theorem tone_sq (x : Cycle d) : tone x * tone x = 1 := by simp [tone,← mul_pow]

theorem tone_nat (n : ℕ) : tone (n : Cycle d) = (-1:ℝ)^n := by
  rw [tone,ZMod.val_natCast]
  conv_rhs => rw [← Nat.mod_add_div n (2*(d+1)),pow_add,pow_mul,pow_mul]
  norm_num

theorem tone_add (x y : Cycle d) : tone (x+y) = tone x * tone y := by
  have h := tone_nat (d := d) (x.val+y.val)
  rw [Nat.cast_add,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,pow_add] at h
  exact h

theorem tone_neg (x : Cycle d) : tone (-x) = tone x := by
  conv_lhs => rw [← mul_one (tone _),← tone_sq x,← mul_assoc,← tone_add,neg_add_cancel]
  simp [tone]

theorem tone_sub (x y : Cycle d) : tone (x-y) = tone x * tone y := by
  rw [sub_eq_add_neg,tone_add,tone_neg]

theorem tone_one : tone (1 : Cycle d) = -1 := by
  simpa using tone_nat (d := d) 1

theorem tone_next (x : Cycle d) : tone (x+1) = -tone x := by
  rw [tone_add,tone_one,mul_neg_one]

theorem next_ne (x : Cycle d) : x+1 ≠ x := by
  intro he
  have hh := tone_next x
  rw [he] at hh
  have ht : tone x = 0 := by linarith
  simpa [ht] using tone_sq x

def ahead (b : Cycle d) (j : Fin (d+1)) : Cycle d := b+j.val
def back (b : Cycle d) (j : Fin (d+1)) : Cycle d := b-1-j.val

theorem back_alt (b : Cycle d) (j : Fin (d+1)) :
    back b j = b + ((2*d+1-j.val : ℕ) : Cycle d) := by
  suffices (-1 : Cycle d) = ((2*d+1 : ℕ) : Cycle d) by
    rw [back,Nat.cast_sub (by omega),sub_eq_add_neg b,this,sub_eq_add_neg,add_assoc,
      sub_eq_add_neg]
  have he := ZMod.natCast_self (2*(d+1))
  have hf : ↑(2*d+1 : ℕ) + (1:Cycle d) = 0 := by
    rw [← Nat.cast_succ,show (2*d+1).succ = 2*(d+1) by omega]
    exact he
  exact (eq_neg_of_add_eq_zero_left hf).symm

theorem tone_back (b : Cycle d) (j : Fin (d+1)) :
    tone (back b j) = -tone (ahead b j) := by
  rw [back,ahead,tone_add,tone_sub,tone_sub,tone_one,mul_neg_one,neg_mul]

def halves (b : Cycle d) : Fin (d+1) ⊕ Fin (d+1) → Cycle d :=
  Sum.elim (ahead b) (back b)

theorem halves_inj (b : Cycle d) : Function.Injective (halves b) := by
  have ha (j : Fin (d+1)) : (ahead b j - b).val = j.val := by
    rw [ahead,add_sub_cancel_left,ZMod.val_natCast_of_lt (by omega)]
  have hb (j : Fin (d+1)) : (back b j - b).val = 2*d+1-j.val := by
    rw [back_alt,add_sub_cancel_left,ZMod.val_natCast_of_lt (by omega)]
  rintro (i | i) (j | j) h <;>
    have he := congrArg (fun x : Cycle d => (x-b).val) h <;>
    simp only [halves,Sum.elim_inl,Sum.elim_inr,ha,hb] at he
  · exact congrArg _ (Fin.ext he)
  · omega
  · omega
  · exact congrArg _ (Fin.ext (by omega))

def cycleEq (b : Cycle d) : Fin (d+1) ⊕ Fin (d+1) ≃ Cycle d :=
  Equiv.ofBijective (halves b) ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨halves_inj b,by simp [Cycle,two_mul]⟩)

theorem next_ahead (b : Cycle d) (i : Fin d) :
    ahead b i.castSucc + 1 = ahead b i.succ := by simp [ahead,add_assoc]

theorem next_back (b : Cycle d) (i : Fin d) :
    back b i.succ + 1 = back b i.castSucc := by simp [back,← sub_sub]

theorem behind (b : Cycle d) : back b 0 + 1 = b := by simp [back]

theorem in_front (b : Cycle d) : ahead b 0 = b := by simp [ahead]

theorem middle (b : Cycle d) : ahead b (Fin.last d) + 1 = back b (Fin.last d) := by
  rw [back_alt,ahead,Fin.val_last,show 2*d+1-d = d+1 by omega,Nat.cast_add,
    Nat.cast_one,add_assoc]

theorem separate (b : Cycle d) (i j : Fin (d+1)) : ahead b i ≠ back b j := by
  intro he
  exact Sum.inl_ne_inr (halves_inj b (a₁ := .inl i) (a₂ := .inr j) he)

end Crystal
end Plaquette
