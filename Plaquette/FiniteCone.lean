module

public import Plaquette.HeightSymbol
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel

/-! Support propagation by the polynomial recursion. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Height
open Tensor

variable {n : ℕ}

def Within (o : Site n) (m : ℕ) (f : Face n) := ∀ x, m < R (x-o) → f x = 0
def Localized (m : ℕ) (A : Op n) :=
  ∀ ⦃o : Site n⦄ ⦃r : ℕ⦄ ⦃f⦄, Within o r f → Within o (r+m) (A *ᵥ f)

variable {a b c : ℕ} {A B : Op n}
theorem Localized.mono (h : Localized a A) (he : a ≤ b) : Localized b A := by
  intro o r f hv x hx
  exact h hv x (lt_of_le_of_lt (Nat.add_le_add_left he _) hx)

theorem Localized.one (a : ℕ) : Localized a (1 : Op n) := by
  intro o r f h x hx
  rw [one_mulVec]; exact h _ (by omega)

theorem Localized.sub (h : Localized a A) (k : Localized a B) : Localized a (A-B) := by
  intro o r f hv x hx
  rw [sub_mulVec,Pi.sub_apply,h hv x hx,k hv x hx,sub_zero]

theorem Localized.mul (h : Localized a A) (k : Localized b B) : Localized (a+b) (A*B) := by
  intro o r f hv
  rw [← mulVec_mulVec,add_comm a b,← add_assoc]
  exact h (k hv)

theorem Localized.smul (h : Localized a A) (t : ℝ) : Localized a (t • A) := by
  intro o r f hv x hx
  rw [smul_mulVec,Pi.smul_apply,h hv x hx,smul_zero]

theorem Localized.sum {ι : Type} {s : Finset ι} {U : ι → Op n}
    (h : ∀ i ∈ s, Localized a (U i)) : Localized a (∑ i ∈ s, U i) := by
  intro o r f hv x hx
  rw [sum_mulVec,Finset.sum_apply]
  exact sum_eq_zero fun i hi => h i hi hv x hx

theorem Localized.pow (h : Localized a A) (j : ℕ) : Localized (j*a) (A^j) := by
  induction j with
  | zero => rw [pow_zero]; exact Localized.one _
  | succ j ih => rw [pow_succ,add_mul,one_mul]; exact ih.mul h

theorem lap_local (n : ℕ) : Localized 1 (lap n) := by
  intro o r f hv x hx
  rw [lap_at]
  refine sum_eq_zero fun i _ => ?_
  have hr := (R_step (x-o) i).2
  have hs := (R_step (x-step i-o) i).1
  rw [show x-step i-o+step i=x-o by abel] at hs
  have he : f (x+step i) = 0 :=
    hv _ (by rw [show x+step i-o=x-o+step i by abel]; omega)
  rw [hv x (by omega),he,hv (x-step i) (by omega)]
  norm_num

end Height
end Plaquette
