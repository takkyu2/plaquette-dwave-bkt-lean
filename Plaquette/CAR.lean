module

public import Plaquette.Shift
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! The occupation matrices represent the canonical anticommutation relations.
All signs are obtained from insertions into finite sets. -/

@[expose] public section
noncomputable section
open Matrix Finset

namespace Plaquette

variable {ι : Type} [DecidableEq ι] (o : ι → ℕ) {i j : ι} {s t : Fock ι}

omit [DecidableEq ι] in
theorem sign_square (i : ι) (t : Fock ι) : signAt o i t * signAt o i t = 1 := by
  rw [← sq, ← sq_abs, sign_abs, one_pow]

theorem sign_insert (i : ι) (hj : j ∉ t) :
    signAt o i (insert j t) = (if o j < o i then -1 else 1) * signAt o i t := by
  unfold signAt
  rw [filter_insert]
  split
  · rw [card_insert_of_notMem (fun h => hj (mem_filter.mp h).1), pow_succ']
  · rw [one_mul]

theorem sign_swap (ho : Function.Injective o) (hij : i ≠ j) (hi : i ∉ t) (hj : j ∉ t) :
    signAt o i (insert j t) * signAt o j t =
      -(signAt o j (insert i t) * signAt o i t) := by
  rw [sign_insert o i hj, sign_insert o j hi]
  rcases lt_or_gt_of_ne (ho.ne hij) with h|h <;>
    simp only [ite_eq_left h, ite_eq_right (not_lt.mpr h.le)] <;> ring

theorem create_col (i : ι) (s : Fock ι) (hi : i ∉ t) :
    create o i s t = if s = insert i t then signAt o i t else 0 := by simp [create, hi]

theorem erase_col (i : ι) (s : Fock ι) (hi : i ∈ t) :
    (create o i)ᵀ s t = if s = t.erase i then signAt o i (t.erase i) else 0 := by
  simp only [create, transpose_apply, of_apply]
  split
  · next h =>
      have he := h.2
      have he' : s = t.erase i := by rw [he, erase_insert h.1]
      rw [ite_eq_left he', he']
  · next h =>
      rw [ite_eq_right]
      rintro rfl
      exact h ⟨notMem_erase _ _, (insert_erase hi).symm⟩

variable [Fintype ι]

theorem mul_create (A : Op ι) (s : Fock ι) (hi : i ∉ t) :
    (A * create o i) s t = A s (insert i t) * signAt o i t := by
  simp only [Matrix.mul_apply, create_col o i _ hi, mul_ite, mul_zero, sum_ite_eq',
    mem_univ, ite_true]

theorem mul_create_zero (A : Op ι) (s : Fock ι) (hi : i ∈ t) :
    (A * create o i) s t = 0 := by simp [Matrix.mul_apply, create, hi]

theorem mul_erase (A : Op ι) (s : Fock ι) (hi : i ∈ t) :
    (A * (create o i)ᵀ) s t = A s (t.erase i) * signAt o i (t.erase i) := by
  simp only [Matrix.mul_apply, erase_col o i _ hi, mul_ite, mul_zero, sum_ite_eq',
    mem_univ, ite_true]

theorem mul_erase_zero (A : Op ι) (s : Fock ι) (hi : i ∉ t) :
    (A * (create o i)ᵀ) s t = 0 := by
  rw [Matrix.mul_apply]
  refine sum_eq_zero fun u _ => ?_
  have hn : t ≠ insert i u := fun h => hi (by rw [h]; simp)
  simp [create, hn]

theorem occupancy (i : ι) : create o i * (create o i)ᵀ = number i := by
  ext s t
  by_cases hi : i ∈ t
  · rw [mul_erase o _ _ hi, create_col o i _ (notMem_erase _ _), insert_erase hi, number,
      diagonal_apply]
    by_cases e : s = t <;> simp [e, hi, sign_square]
  · rw [mul_erase_zero o _ _ hi, number, diagonal_apply]
    by_cases e : s = t <;> simp [e, hi]

theorem vacancy (i : ι) : (create o i)ᵀ * create o i = 1 - number i := by
  ext s t
  by_cases hi : i ∈ t
  · rw [mul_create_zero o _ _ hi, Matrix.sub_apply, Matrix.one_apply, number, diagonal_apply]
    by_cases e : s = t <;> simp [e, hi]
  · rw [mul_create o _ _ hi, erase_col o i _ (mem_insert_self i t), erase_insert hi,
      Matrix.sub_apply, Matrix.one_apply, number, diagonal_apply]
    by_cases e : s = t <;> simp [e, hi, sign_square]

theorem car_pp (ho : Function.Injective o) (i j : ι) :
    create o i * create o j + create o j * create o i = 0 := by
  ext s t
  rw [Matrix.add_apply, Matrix.zero_apply]
  by_cases hi : i ∈ t
  · rw [mul_create_zero o _ _ hi, add_zero]
    by_cases hj : j ∈ t
    · exact mul_create_zero o _ _ hj
    rw [mul_create o _ _ hj]
    simp [create, hi]
  by_cases hj : j ∈ t
  · rw [mul_create_zero o _ _ hj, zero_add, mul_create o _ _ hi]
    simp [create, hj]
  rw [mul_create o _ _ hj, mul_create o _ _ hi]
  by_cases h : i = j
  · subst j; simp [create]
  rw [create_col o i _ (by simp [hi,h]), create_col o j _ (by simp [hj,Ne.symm h]),
    insert_comm i j t]
  split
  · exact neg_eq_iff_add_eq_zero.mp (by rw [sign_swap o ho h hi hj, neg_neg])
  · ring

theorem car_mp (ho : Function.Injective o) (i j : ι) :
    (create o i)ᵀ * create o j + create o j * (create o i)ᵀ =
      if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst j
    rw [vacancy, occupancy, sub_add_cancel, ite_eq_left rfl]
  rw [ite_eq_right h]
  ext s t
  rw [Matrix.add_apply, Matrix.zero_apply]
  by_cases hj : j ∈ t
  · rw [mul_create_zero o _ _ hj, zero_add]
    by_cases hi : i ∈ t
    · rw [mul_erase o _ _ hi]
      simp [create, hj, Ne.symm h]
    exact mul_erase_zero o _ _ hi
  by_cases hi : i ∈ t
  · let u := t.erase i
    have hi' : i ∉ u := notMem_erase _ _
    have hj' : j ∉ u := fun e => hj (mem_of_mem_erase e)
    have ht : insert i u = t := insert_erase hi
    have hh : (insert j t).erase i = insert j u := by rw [erase_insert_of_ne (Ne.symm h)]
    rw [mul_create o _ _ hj, mul_erase o _ _ hi,
      erase_col o i _ (mem_insert_of_mem hi), hh, create_col o j _ hj']
    change (if s = insert j u then signAt o i (insert j u) else 0) * signAt o j t +
      (if s = insert j u then signAt o j u else 0) * signAt o i u = 0
    split
    · rw [← ht, sign_insert o i hj', sign_insert o j hi']
      rcases lt_or_gt_of_ne (ho.ne h) with a|a <;>
        simp only [ite_eq_left a, ite_eq_right (not_lt.mpr a.le)] <;> ring
    · ring
  rw [mul_erase_zero o _ _ hi, add_zero, mul_create o _ _ hj]
  have hn (a : Fock ι) : insert j t ≠ insert i a := by
    intro he
    have : i ∈ insert j t := by rw [he]; simp
    simp [hi, h] at this
  simp [create, hn]

theorem hop_bracket (ho : Function.Injective o) (i j k : ι) :
    hop o i j * create o k - create o k * hop o i j =
      if j = k then create o i else 0 := by
  have ha := congrArg (fun X => create o i * X) (car_mp o ho j k)
  have hb := congrArg (fun X => X * (create o j)ᵀ) (car_pp o ho i k)
  simp only [mul_add, add_mul, mul_ite, mul_one, mul_zero, zero_mul, Matrix.mul_assoc] at ha hb
  rw [hop, Matrix.mul_assoc, ← ha]
  change _ + create o k * (create o i * (create o j)ᵀ) = 0 at hb
  rw [← neg_eq_iff_add_eq_zero.mpr hb]
  abel

end Plaquette
