module

public import Plaquette.Mixer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The mixer excites both ends, and commutes with the full algebra
outside the edge. No spectral choice on a degenerate subspace enters these claims. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Lattice
open Tensor Local


variable {κ : Type} [Fintype κ] [DecidableEq κ]

variable {L R : Rep κ} (p q : Bool) (h : Apart L R)
include h

theorem bed_rev : bed R L = bed L R := (h.left sieve_even sieve).symm.eq

omit h in
theorem bed_left : L.P * bed L R = bed L R := by
  change L.P * (L.P * R.P) = L.P * R.P
  rw [← Matrix.mul_assoc,L.P_proj.idem]

theorem bed_right : R.P * bed L R = bed L R := by
  rw [← bed_rev h]
  exact bed_left

theorem bed_beam : bed L R * beam L R p q * bed L R = 0 := by
  have he : bed L R * L.P = bed L R := by
    have ht := congrArg Matrix.transpose (bed_left (L := L) (R := R))
    rwa [transpose_mul,L.P_proj.symm.eq,(bed_proj h).symm.eq] at ht
  have hh := congrArg (fun X => bed L R * X * bed L R) (beam_clear p q h)
  simp only [← Matrix.mul_assoc,he, mul_zero,zero_mul] at hh
  rwa [Matrix.mul_assoc _ L.P (bed L R),bed_left] at hh

theorem pairH_P : Commute (pairH L R) L.P := by
  apply Commute.add_left
  · exact L.HP.trans L.PH.symm
  · exact (h.left sieve_even exactH).symm

theorem mixer_left : L.P * mixer L R p q = 0 := by
  apply vanish_range (pairH_sym L R) (mixer_range p q h) (pairH_P h)
  rw [mixer_eq p q h,bed,← Matrix.mul_assoc (beam _ _ _ _),← Matrix.mul_assoc,
    ← Matrix.mul_assoc,beam_clear _ _ h,zero_mul]

theorem mixer_rev : mixer R L q p = mixer L R p q := by
  have he : pairH R L = pairH L R := add_comm _ _
  obtain ⟨X,hX⟩ := mixer_range p q h
  obtain ⟨Y,hY⟩ := mixer_range q p h.symm
  apply sub_eq_zero.mp
  refine in_range_zero (pairH_sym L R) ?_ ⟨Y-X,?_⟩
  · rw [Matrix.mul_sub,mixer_eq p q h,← he,mixer_eq q p h.symm,beam_rev p q h,bed_rev h,sub_self]
  · rw [Matrix.mul_sub,hX,← he,hY]

theorem mixer_right : R.P * mixer L R p q = 0 := by
  rw [← mixer_rev p q h,mixer_left _ _ h.symm]

theorem mixer_far {E : Rep κ} (hl : Apart E L) (hr : Apart E R) (A : Op Orb) :
    Commute (E.atSite A) (mixer L R p q) := by
  apply Commute.symm
  apply commute_range (pairH_sym L R) (mixer_range p q h)
  · exact ((hl.right H_even A).add_right (hr.right H_even A)).symm
  · rw [mixer_eq p q h]
    exact ((beam_far L R p q hl hr A).mul_right
      ((hl.right sieve_even A).mul_right (hr.right sieve_even A))).symm

theorem mixer_vanish : bed L R * mixer L R p q = 0 := by
  rw [bed,Matrix.mul_assoc,mixer_right p q h,mul_zero]

theorem mixer_H : mixer L R p q * pairH L R = 0 := by
  have hh : bed L R * pairH L R = 0 := by
    change L.P * R.P * (L.H + R.H) = 0
    rw [Matrix.mul_add,Matrix.mul_assoc L.P R.P R.H,R.PH,mul_zero,add_zero,
      (h.left sieve_even sieve).eq,Matrix.mul_assoc,L.PH,mul_zero]
  rw [← mixer_bed p q h,Matrix.mul_assoc,hh,mul_zero]

end Lattice
end Plaquette
