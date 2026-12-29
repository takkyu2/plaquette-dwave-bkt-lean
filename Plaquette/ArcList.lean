module

public import Plaquette.Covar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! Enumerate the diagonal and all separations by a bond, a depth and the parity of the distance. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Crystal
open Surface Plaquette.Lattice Time
namespace Layer
set_option synthInstance.maxSize 4096


variable {n d : ℕ}


abbrev Marks (d : ℕ) := Cycle d × Fin (d+1) × Bool

def arc (p : Marks d) : Cycle d × Cycle d :=
  (ahead p.1 p.2.1 + p.2.2.toNat,Crystal.back p.1 p.2.1)

theorem arc_gap (p : Marks d) :
    ((arc p).1 - (arc p).2 - 1).val = 2*p.2.1.val + p.2.2.toNat := by
  have hh : 2*p.2.1.val + p.2.2.toNat < 2*(d+1) := by
    have he : p.2.2.toNat ≤ 1 := by cases p.2.2 <;> decide
    omega
  rw [← ZMod.val_natCast_of_lt hh]
  simp only [arc,ahead,Crystal.back,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  congr 1; ring

theorem arc_injective (d : ℕ) : Function.Injective (arc (d := d)) := by
  rintro ⟨b,i,s⟩ ⟨c,j,t⟩ h
  have he := arc_gap (b,i,s)
  rw [h,arc_gap] at he
  change 2*j.val + t.toNat = 2*i.val + s.toNat at he
  have hi : i = j ∧ s = t := by
    cases s <;> cases t <;> simp [Fin.ext_iff] at he ⊢ <;> omega
  obtain ⟨rfl,rfl⟩ := hi
  have hb := congrArg Prod.snd h
  change b-1-i.val = c-1-i.val at hb
  rw [sub_left_inj,sub_left_inj] at hb
  rw [hb]

def arcEquiv (d : ℕ) : Marks d ≃ Cycle d × Cycle d :=
  Equiv.ofBijective arc ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨arc_injective d,by simp [Marks,Cycle]; ring⟩)

theorem diagonal_cost (A : Fin (d+1) → ℝ) (B : Fin d → ℝ)
    (ha : ∀ i, 0 ≤ A i)
    (he : ∀ j : Fin d, 0 ≤ A j.castSucc + A j.succ + 2*B j) :
    0 ≤ (∑ i, A i) + ∑ j, B j := by
  have ht := sum_nonneg (s := univ) fun j _ => he j
  rw [sum_add_distrib,sum_add_distrib,← Finset.mul_sum] at ht
  have h0 := Fin.sum_univ_succ A
  have hn := Fin.sum_univ_castSucc A
  linarith only [ht,h0,hn,ha 0,ha (Fin.last d)]

theorem arc_bound (C : Cycle d → Cycle d → ℝ)
    (ha : ∀ b j, 0 ≤ C (ahead b j) (Crystal.back b j))
    (hh : ∀ b (j : Fin d), 0 ≤ C (ahead b j.castSucc) (Crystal.back b j.castSucc) +
      C (ahead b j.succ) (Crystal.back b j.succ) +
      2*C (ahead b j.succ) (Crystal.back b j.castSucc)) :
    (∑ x, C x x) ≤ ∑ x, ∑ y, C x y := by
  have hp (b : Cycle d) :
      C (Crystal.back b (Fin.last d)) (Crystal.back b (Fin.last d)) ≤
        ∑ i : Fin (d+1), (C (ahead b i + 1) (Crystal.back b i) +
          C (ahead b i) (Crystal.back b i)) := by
    rw [sum_add_distrib,Fin.sum_univ_castSucc (fun i => C (ahead b i + 1) (Crystal.back b i)),middle]
    simp only [next_ahead]
    linarith only [diagonal_cost (fun i => C (ahead b i) (Crystal.back b i))
      (fun i => C (ahead b i.succ) (Crystal.back b i.castSucc)) (ha b) (hh b)]
  have hs := sum_le_sum (s := univ) fun b _ => hp b
  have he := Equiv.sum_comp (arcEquiv d) (fun p => C p.1 p.2)
  have hv := Equiv.sum_comp (Equiv.subRight (1 + ((Fin.last d).val : Cycle d)))
    (fun x => C x x)
  simp only [Equiv.subRight_apply,← sub_sub] at hv
  simp only [Marks,Fintype.sum_prod_type,Fintype.sum_bool,
    show ∀ p : Marks d, arcEquiv d p = arc p from fun _ => rfl,arc,Bool.toNat_true,
    Bool.toNat_false,Nat.cast_zero,Nat.cast_one,add_zero] at he
  rw [← he,← hv]
  exact hs
end Layer


end Crystal
end Plaquette
