module

public import Plaquette.WalkDiff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel

/-! Compact neutral charges can be transported to a reference point at a scale-independent cost. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Height
open Tensor

variable {n : ℕ}

variable {X Y : Label n} {a b k m j : ℕ} {r s p q : ℝ} {f g : Face n}

variable {o : Site n}

theorem Near.center {x : Site n} (h : Near {o} a x) : R (x-o) ≤ a := by
  simpa [Near] using h

theorem AtScale.center (h : AtScale X a r k f p)
    (hc : ∀ x ∈ X, R (x-o) ≤ b) : AtScale {o} (a+b) r k f p := by
  induction h with
  | null => exact .null
  | atom hx is hl hu =>
    obtain ⟨u,ht,hx⟩ := hx
    exact .atom (near_center ((chain_dist _ u _).trans (Nat.add_le_add hx (hc _ ht)))) is hl hu
  | add _ _ ih ik => exact ih.add ik
  | mul _ t ih => exact ih.mul t
  | raise _ he ih => exact ih.raise he

def centerAt (o : Site n) (f : Face n) := f - (∑ x, f x) • dot o

theorem centerAt_add (o : Site n) (f g : Face n) :
    centerAt o (f+g) = centerAt o f + centerAt o g := by
  simp only [centerAt,Pi.add_apply,sum_add_distrib,add_smul]
  abel

theorem centerAt_smul (o : Site n) (f : Face n) (s : ℝ) :
    centerAt o (s • f) = s • centerAt o f := by
  simp only [centerAt,Pi.smul_apply,smul_eq_mul,← Finset.mul_sum,mul_smul,smul_sub]

theorem AtScale.project (h : AtScale {o} a r 0 f p) (hr : 0 < r) :
    AtScale {o} (2*a) r 1 (centerAt o f) ((1+2*a*r⁻¹)*p) := by
  induction h with
  | null =>
    rw [mul_zero,show centerAt o 0 = 0 by simp [centerAt]]
    exact .null
  | @atom x hx is _ hu =>
    cases is with
    | nil =>
      have he : centerAt o (dot x) = dot x-dot o := by simp [centerAt,dot,Pi.single_apply]
      rw [deriv_nil,he,List.length_nil,pow_zero,mul_one]
      have hm := move_atom hx.center hr (is:=[]) (by simp)
      simp only [deriv_nil,List.length_nil,zero_add,pow_one] at hm
      exact hm.raise (by linarith)
    | cons i is =>
      have hm := AtScale.atom (r:=r) (m:=1) (hx.mono (by omega : a ≤ 2*a) (Finset.Subset.refl _))
        (i::is) (by simp) hu
      rw [centerAt,hm.zero_sum,zero_smul,sub_zero]
      exact hm.raise (le_mul_of_one_le_left (by positivity) (by
        exact le_add_of_nonneg_right (by positivity)))
  | add _ _ ih ik =>
    rw [centerAt_add,mul_add]
    exact ih.add ik
  | mul _ t ih =>
    rw [centerAt_smul,mul_left_comm]
    exact ih.mul t
  | raise _ he ih => exact ih.raise (mul_le_mul_of_nonneg_left he (by positivity))

theorem AtScale.neutral (h : AtScale {o} a r 0 f p) (hr : 0 < r) (hf : ∑ x, f x = 0) :
    AtScale {o} (2*a) r 1 f ((1+2*a*r⁻¹)*p) := by
  have hm := h.project hr
  rw [centerAt,hf,zero_smul,sub_zero] at hm
  exact hm

end Height
end Plaquette
