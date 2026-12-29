module

public import Plaquette.Fock
public import Plaquette.Bound
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Weighted charge selection rule and matrix bounds in the occupation basis.
The first two composition laws follow the shift argument in QXY/Charge. -/

@[expose] public section
noncomputable section

open Matrix Finset

namespace Plaquette

variable {I : Type} {v : I → ℝ} {A B : Matrix I I ℝ} {p q : ℝ}

def Shift (v : I → ℝ) (A : Matrix I I ℝ) (p : ℝ) : Prop :=
  ∀ i j, A i j ≠ 0 → v i - v j = p

theorem Shift.transpose (h : Shift v A p) : Shift v Aᵀ (-p) := by
  intro i j e
  rw [← h j i e, neg_sub]

theorem Shift.mul [Fintype I] (h : Shift v A p) (k : Shift v B q) :
    Shift v (A * B) (p+q) := by
  intro i j e
  rw [Matrix.mul_apply] at e
  obtain ⟨l, _, hl⟩ := exists_ne_zero_of_sum_ne_zero e
  obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hl
  rw [← h i l ha, ← k l j hb, sub_add_sub_cancel]

theorem Shift.smul (h : Shift v A p) (c : ℝ) : Shift v (c • A) p := by
  intro i j e
  exact h _ _ (right_ne_zero_of_mul e)

theorem Shift.add (h : Shift v A p) (k : Shift v B p) : Shift v (A+B) p := by
  intro i j e
  by_cases hh : A i j = 0
  · exact k _ _ (by simpa [hh] using e)
  · exact h i j hh

theorem Shift.sum {α : Type} {d : Finset α} {f : α → Matrix I I ℝ}
    (h : ∀ a ∈ d, Shift v (f a) p) : Shift v (∑ a ∈ d, f a) p := by
  intro i j e
  rw [Matrix.sum_apply] at e
  obtain ⟨l,hl,hne⟩ := exists_ne_zero_of_sum_ne_zero e
  exact h l hl i j hne

theorem Shift.block {ι : Type} [DecidableEq ι] {w : Fock ι → ℝ} {M : Op ι}
    (h : Shift w M p) (k : Option ℕ) :
    Shift (fun s : Sector ι k => w s.val) (block k M) p :=
  fun _ _ e => h _ _ e

variable {ι : Type} [DecidableEq ι] (o : ι → ℕ)

def charge (f : ι → ℝ) (s : Fock ι) : ℝ := ∑ i ∈ s, f i

theorem create_shift (f : ι → ℝ) (i : ι) :
    Shift (charge f) (create o i) (f i) := by
  intro s t h
  simp only [create, of_apply] at h
  obtain ⟨hi,rfl⟩ := of_not_not (fun hn => h (ite_eq_right hn))
  rw [charge, charge, sum_insert hi, add_sub_cancel_right]

theorem number_shift (f : ι → ℝ) (i : ι) :
    Shift (charge f) (number i) 0 := by
  intro s t h
  have e : s = t := by
    by_contra hh
    exact h (diagonal_apply_ne _ hh)
  rw [e, sub_self]

omit [DecidableEq ι] in
theorem order_injective [Fintype ι] : Function.Injective (order (ι := ι)) :=
  fun _ _ h => (Fintype.equivFin ι).injective (Fin.ext h)

omit [DecidableEq ι] in
theorem sector_nonempty [Fintype ι] {k : Option ℕ} (h : valid ι k) :
    Nonempty (Sector ι k) := by
  cases k with
  | none => exact ⟨∅, Or.inl rfl⟩
  | some m =>
    obtain ⟨s,_,hs⟩ := exists_subset_card_eq
      (s := (univ : Finset ι)) (by simpa using h m rfl : m ≤ (univ : Finset ι).card)
    exact ⟨s, Or.inr (congrArg some hs.symm)⟩

omit [DecidableEq ι] in
theorem sign_abs (i : ι) (s : Fock ι) : |signAt o i s| = 1 := by
  simp [signAt, abs_pow]

variable [Fintype ι]

theorem hop_shift (f : ι → ℝ) (i j : ι) :
    Shift (charge f) (hop o i j) (f i - f j) :=
  (create_shift o f i).mul (create_shift o f j).transpose

theorem create_bound (i : ι) : Bound (create o i) 1 := by
  have aux (s t : Fock ι) :
      |create o i s t| = if i ∉ t ∧ s = insert i t then 1 else 0 := by
    simp only [create, of_apply]
    split <;> simp [sign_abs]
  constructor
  · intro s
    rw [sum_eq_single_of_mem (s.erase i) (mem_univ _)]
    · rw [aux]; split <;> simp
    · intro t _ ht
      rw [aux, ite_eq_right]
      rintro ⟨hi,rfl⟩
      exact ht (erase_insert hi).symm
  · intro t
    rw [sum_eq_single_of_mem (insert i t) (mem_univ _)]
    · rw [aux]; split <;> simp
    · intro s _ hs
      rw [aux, ite_eq_right]
      exact fun h => hs h.2

theorem hop_bound (i j : ι) : Bound (hop o i j) 1 :=
  (create_bound o i).mul_one (create_bound o j).transpose

theorem singlet_bound (v w : Bool → ι) : Bound (singlet o v w) (1+1) :=
  ((create_bound o _).mul_one (create_bound o _)).add
    ((create_bound o _).mul_one (create_bound o _))

theorem D_bound (u : Fin 4 → Bool → ι) : Bound (D o u) 1 := by
  have h (i : Fin 4) : Bound (((-1 : ℝ)^i.val) • singlet o (u i) (u (i+1))) (1+1) := by
    simpa only [abs_pow, abs_neg, abs_one, one_pow, one_mul] using
      (singlet_bound o (u i) (u (i+1))).smul ((-1 : ℝ)^i.val)
  have h' := (Bound.sum_const h).smul (1/8)
  norm_num at h'
  exact h'

theorem D_shift {f : ι → ℝ} {u : Fin 4 → Bool → ι} {c : ℝ}
    (h : ∀ i b, f (u i b) = c) : Shift (charge f) (D o u) (2*c) := by
  refine Shift.smul (Shift.sum fun i _ => Shift.smul (Shift.add ?_ ?_) _) _
  · simpa [h, two_mul] using
      (create_shift o f (u i false)).mul (create_shift o f (u (i+1) true))
  · simpa [h, two_mul] using
      (create_shift o f (u (i+1) false)).mul (create_shift o f (u i true))

end Plaquette
