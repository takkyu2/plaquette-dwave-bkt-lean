module

public import Plaquette.SymmetricPart
import Mathlib.Tactic.GCongr

/-! Schur bounds for signed matrices, stable under charge restriction. -/

@[expose] public section
noncomputable section
open Matrix Finset

namespace Plaquette

variable {I : Type} [Fintype I] {A B : Matrix I I ℝ} {r s : ℝ}

theorem Bound.mono (h : Bound A r) (hrs : r ≤ s) : Bound A s :=
  ⟨fun i => (h.1 i).trans hrs, fun i => (h.2 i).trans hrs⟩

theorem Bound.transpose (h : Bound A r) : Bound Aᵀ r := ⟨h.2, h.1⟩

theorem Bound.neg (h : Bound A r) : Bound (-A) r := by simpa [Bound] using h

theorem Bound.smul (h : Bound A r) (c : ℝ) : Bound (c • A) (|c| * r) := by
  constructor <;> intro i <;>
    simp only [Matrix.smul_apply, smul_eq_mul, abs_mul, ← Finset.mul_sum]
  · exact mul_le_mul_of_nonneg_left (h.1 i) (abs_nonneg _)
  · exact mul_le_mul_of_nonneg_left (h.2 i) (abs_nonneg _)

theorem Bound.add (h : Bound A r) (k : Bound B s) : Bound (A + B) (r+s) := by
  constructor <;> intro i <;> simp only [Matrix.add_apply] <;>
    refine (sum_le_sum fun j _ => abs_add_le _ _).trans ?_ <;> rw [sum_add_distrib]
  · exact add_le_add (h.1 i) (k.1 i)
  · exact add_le_add (h.2 i) (k.2 i)

theorem Bound.sum {α : Type} {d : Finset α} {f : α → Matrix I I ℝ} {b : α → ℝ}
    (h : ∀ a ∈ d, Bound (f a) (b a)) : Bound (∑ a ∈ d, f a) (∑ a ∈ d, b a) := by
  constructor <;> intro i <;> simp only [Matrix.sum_apply] <;>
    refine (sum_le_sum fun j _ => abs_sum_le_sum_abs _ _).trans ?_ <;> rw [sum_comm]
  · exact sum_le_sum fun a ha => (h a ha).1 i
  · exact sum_le_sum fun a ha => (h a ha).2 i

theorem Bound.sum_const {α : Type} [Fintype α] {f : α → Matrix I I ℝ}
    (h : ∀ a, Bound (f a) r) : Bound (∑ a, f a) (Fintype.card α * r) := by
  simpa using (Bound.sum (b := fun _ => r) (d := univ) (f := f) fun a _ => h a)

theorem Bound.rows (h : Bound A r) (k : Bound B s) (hs : 0 ≤ s) (i : I) :
    ∑ j, |(A * B) i j| ≤ r * s := by
  simp only [Matrix.mul_apply]
  refine (sum_le_sum fun j _ => abs_sum_le_sum_abs _ _).trans ?_
  rw [sum_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (h.1 i) hs)
  rw [Finset.sum_mul]
  refine sum_le_sum fun j _ => ?_
  simp only [abs_mul, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (k.1 j) (abs_nonneg _)

theorem Bound.mul (h : Bound A r) (k : Bound B s) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    Bound (A * B) (r*s) := by
  refine ⟨h.rows k hs, fun i => ?_⟩
  simpa only [← transpose_mul, transpose_apply, mul_comm s r] using
    k.transpose.rows h.transpose hr i

theorem Bound.mul_one (h : Bound A 1) (k : Bound B 1) : Bound (A * B) 1 := by
  simpa using h.mul k zero_le_one zero_le_one

theorem Bound.restrict {J : Type} [Fintype J] (h : Bound A r)
    {e : J → I} (he : Function.Injective e) : Bound (A.submatrix e e) r := by
  classical
  have aux (f : I → ℝ) : ∑ j, |f (e j)| ≤ ∑ i, |f i| := by
    rw [← Finset.sum_image (f := fun i => |f i|) he.injOn]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; exact abs_nonneg _)
  exact ⟨fun j => (aux (A (e j))).trans (h.1 _),
         fun j => (aux (fun i => A i (e j))).trans (h.2 _)⟩

theorem abs_insertion [DecidableEq I] [Nonempty I] (h : Bound B r) (hr : 0 ≤ r)
    (A : Matrix I I ℝ) : |(NormedSpace.exp A * B).trace| ≤
      r * (NormedSpace.exp (symmPart A)).trace := by
  refine abs_le.mpr ⟨?_, insertion h hr A⟩
  simpa only [mul_neg, trace_neg, neg_le] using insertion h.neg hr A

end Plaquette
