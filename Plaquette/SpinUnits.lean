module

public import Plaquette.Places
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Matrix units on the tuned doublet in the full one-square
algebra. All off-doublet components vanish. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Lattice
open Tensor Local


abbrev sieve := low center
abbrev atom := state center

def unit (a b : Bool) := vecMulVec (atom a) (atom b)
def seat (a : Bool) (x : Vec) := vecMulVec x (atom a)

theorem atom_even (a : Bool) : parity *ᵥ atom a = atom a := by
  cases a
  · exact even_s _
  · exact even_b _

theorem atom_zero (a : Bool) : exactH *ᵥ atom a = 0 := by
  cases a
  · exact center_matches.s_zero
  · exact center_matches.b_zero

theorem atom_at (a : Bool) : sieve *ᵥ atom a = atom a := by
  rw [low_act]
  exact (center_matches.kernel_iff _).mp (atom_zero _)

theorem sieve_even : Commute parity sieve :=
  (low_even center).trans (even_low center).symm

theorem H_even : Commute parity exactH := by
  ext s t
  rw [parity,diagonal_mul,mul_diagonal]
  by_cases h : exactH s t = 0
  · rw [h,mul_zero,zero_mul]
  have h' := (base_shift center 2 tuned) s t h
  rw [charge_one,charge_one,sub_eq_zero] at h'
  have ht : s.card = t.card := by exact_mod_cast h'
  rw [ht,mul_comm]

theorem H_sieve : exactH * sieve = 0 := by
  have he := center_matches.high_base
  rw [high,sub_mul,one_mul,sub_eq_self] at he
  have ht := congrArg Matrix.transpose he
  rwa [transpose_mul,exactSym.eq,(low_proj _).symm.eq,transpose_zero] at ht

theorem sieve_H : sieve * exactH = 0 := by
  have he := center_matches.high_base
  rw [high,sub_mul,one_mul,sub_eq_self] at he
  exact he

theorem unit_tr (a b : Bool) : (unit a b)ᵀ = unit b a := transpose_vecMulVec _ _

theorem unit_mul (a b c d : Bool) :
    unit a b * unit c d = if b = c then unit a d else 0 := by
  rw [unit,unit,vecMulVec_mul_vecMulVec,norm_state,unit]
  split <;> simp

theorem unit_l (a b : Bool) : sieve * unit a b = unit a b := by
  rw [unit,mul_vecMulVec,atom_at]

theorem unit_r (a b : Bool) : unit a b * sieve = unit a b := by
  rw [unit,vecMulVec_mul,← mulVec_transpose,(low_proj _).symm.eq,atom_at]

theorem unit_even (a b : Bool) : Commute parity (unit a b) := by
  rw [Commute,SemiconjBy,unit,mul_vecMulVec,vecMulVec_mul,← mulVec_transpose,
    parity_sym.eq,atom_even,atom_even]

theorem sieve_eq : sieve = ∑ a, unit a a := by rw [Fintype.sum_bool,add_comm]; rfl

theorem seat_r (a : Bool) (x : Vec) : seat a x * sieve = seat a x := by
  rw [seat,vecMulVec_mul,← mulVec_transpose,(low_proj _).symm.eq,atom_at]

theorem seat_sq (x y : Vec) (a b : Bool) :
    (seat a x)ᵀ * seat b y = (x ⬝ᵥ y) • unit a b := by
  rw [seat,seat,transpose_vecMulVec,vecMulVec_mul_vecMulVec,vecMulVec_smul]
  rfl

theorem seat_act (a : Bool) (i : Orb) (t : Bool) :
    seat a (particle a t i) = act1 t i * unit a a := by
  rw [seat,unit,mul_vecMulVec]
  rfl

theorem parity_act (i : Orb) (t : Bool) :
    parity * act1 t i = -(act1 t i * parity) := by
  cases t
  · exact parity_C _
  · exact parity_D _

theorem cut_act (i : Orb) (t : Bool) :
    sieve * (act1 t i * sieve) = 0 := by
  have he : sieve * (act1 t i * sieve) = -(sieve * (act1 t i * sieve)) := by
    conv_lhs => lhs; rw [show sieve = sieve * parity from (even_low _).symm]
    rw [Matrix.mul_assoc,← Matrix.mul_assoc parity,parity_act,neg_mul,Matrix.mul_assoc (act1 t i),
      show parity * sieve = sieve from low_even _,mul_neg]
  ext u v
  have hv := congrFun (congrFun he u) v
  rw [Matrix.neg_apply] at hv
  rw [Matrix.zero_apply]
  linarith

end Lattice
end Plaquette
