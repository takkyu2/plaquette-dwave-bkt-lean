module

public import Plaquette.ProbeUnit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Local atomic decompositions by differences of order at most two. The first index is the minimum allowed order. No minimizer of a seminorm is needed. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Height
open Tensor

variable {n : ℕ}


inductive AtScale (X : Label n) (a : ℕ) (r : ℝ) (m : ℕ) : Face n → ℝ → Prop
  | null : AtScale X a r m 0 0
  | atom {x : Site n} (hx : Near X a x) (is : List Bool)
      (hl : m ≤ is.length) (hu : is.length ≤ 2) :
      AtScale X a r m (derivs is (dot x)) (r⁻¹^is.length)
  | add {f g : Face n} {p q : ℝ} (h : AtScale X a r m f p)
      (k : AtScale X a r m g q) : AtScale X a r m (f+g) (p+q)
  | mul {f : Face n} {p : ℝ} (h : AtScale X a r m f p) (t : ℝ) :
      AtScale X a r m (t • f) (|t| *p)
  | raise {f : Face n} {p q : ℝ} (h : AtScale X a r m f p) (he : p ≤ q) :
      AtScale X a r m f q

variable {X Y : Label n} {a b k m j : ℕ} {r s p q : ℝ} {f g : Face n}

theorem AtScale.nonneg (h : AtScale X a r m f p) (hr : 0 < r) : 0 ≤ p := by
  induction h with
  | null => exact le_rfl
  | atom => positivity
  | add _ _ ih ik => exact add_nonneg ih ik
  | mul _ _ ih => exact mul_nonneg (abs_nonneg _) ih
  | raise _ he ih => exact ih.trans he

theorem AtScale.mono (h : AtScale X a r m f p) (hx : X ⊆ Y) (ha : a ≤ b)
    (hk : k ≤ m) : AtScale Y b r k f p := by
  induction h with
  | null => exact .null
  | atom hy is hl hu => exact .atom (hy.mono ha hx) is (hk.trans hl) hu
  | add _ _ ih ik => exact ih.add ik
  | mul _ t ih => exact ih.mul t
  | raise _ he ih => exact ih.raise he

theorem AtScale.sub (h : AtScale X a r m f p) (k : AtScale X a r m g q) :
    AtScale X a r m (f-g) (p+q) := by
  simpa [sub_eq_add_neg] using h.add (k.mul (-1))

theorem AtScale.sum {I : Type} {f : I → Face n} {p : I → ℝ} {t : Finset I}
    (h : ∀ i ∈ t, AtScale X a r m (f i) (p i)) :
    AtScale X a r m (∑ i ∈ t, f i) (∑ i ∈ t, p i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using (AtScale.null (X:=X) (a:=a) (r:=r) (m:=m))
  | @insert i t hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun z hz => h _ (mem_insert_of_mem hz))

theorem AtScale.change (h : AtScale X a r m f p) (hr : 0 < r) (hrs : r ≤ s) :
    AtScale X a s m f ((r/s)^m*p) := by
  have hs := hr.trans_le hrs
  induction h with
  | null => rw [mul_zero]; exact .null
  | atom hx is hl hu =>
    refine (AtScale.atom hx is hl hu).raise ?_
    rw [show s⁻¹ ^ is.length = (r/s)^is.length*r⁻¹^is.length by
      rw [← mul_pow]; congr 1; field_simp]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one (by positivity) ((div_le_one hs).mpr hrs) hl) (by positivity)
  | add _ _ ih ik => rw [mul_add]; exact ih.add ik
  | mul _ t ih => rw [mul_left_comm]; exact ih.mul t
  | raise _ he ih => exact ih.raise (mul_le_mul_of_nonneg_left he (by positivity))

theorem Near.unit {x : Site n} (h : Near X a x) : Lives X a (dot x) := by
  intro y hy
  by_cases he : y = x
  · exact he.symm ▸ h
  exact False.elim (hy (by simp [dot,he]))

theorem Near.derivative {x : Site n} (h : Near X a x) (is : List Bool) :
    Lives X (a+is.length) (derivs is (dot x)) := by
  induction is with
  | nil => exact h.unit
  | cons i is ih =>
    rw [List.length_cons,← add_assoc]
    exact ih.act (local_along ..)

theorem AtScale.locality (h : AtScale X a r m f p) : Lives X (a+2) f := by
  induction h with
  | null => exact fun _ hx => absurd rfl hx
  | atom hx is _ hu => exact (hx.derivative is).mono (by omega) (Finset.Subset.refl _)
  | add _ _ ih ik => exact ih.add ik
  | mul _ t ih => exact ih.smul t
  | raise _ _ ih => exact ih

theorem AtScale.zero_sum (h : AtScale X a r 1 f p) : ∑ x, f x = 0 := by
  induction h with
  | null => simp
  | atom hx is hl _ =>
    cases is with
    | nil => simp at hl
    | cons i is => exact mmass (step i) _
  | add _ _ ih ik => simp [sum_add_distrib,ih,ik]
  | mul _ t ih => simp [← Finset.mul_sum,ih]
  | raise _ _ ih => exact ih

end Height
end Plaquette
