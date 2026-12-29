module

public import Plaquette.LineEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-! Centered product measures and real trial flows on the planar torus. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Crystal
namespace Sheet
open Flow
set_option synthInstance.maxSize 4096


variable {d k j : ℕ}


abbrev Board (d : ℕ) := Grid 2 d
abbrev Signal (d : ℕ) := Board d → ℝ
abbrev Pipes (d : ℕ) := Fin 2 → Signal d

def entries (d : ℕ) : Cycle d × Cycle d ≃ Board d where
  toFun ij := ![ij.1,ij.2]
  invFun y := (y 0,y 1)
  left_inv _ := rfl
  right_inv y := by funext i; fin_cases i <;> rfl

theorem board_sum (f : Signal d) :
    ∑ x, f x = ∑ i, ∑ j, f ![i,j] := by
  rw [← Equiv.sum_comp (entries d),Fintype.sum_prod_type]; rfl

def field (A B : Cycle d → ℝ) (x : Board d) := A (x 0) * B (x 1)

def pad (x : Board d) (k : ℕ) := field (rho (x 0) k) (rho (x 1) k)

theorem field_sum (A B : Cycle d → ℝ) :
    ∑ x, field A B x = (∑ i, A i)*(∑ i, B i) := by
  rw [board_sum,Finset.sum_mul]
  simp only [Finset.mul_sum]
  rfl

theorem pad_mass (x : Board d) (k : ℕ) : ∑ y, pad x k y = 1 := by
  rw [pad,field_sum,rho_sum,rho_sum,one_mul]

theorem pad_pos (x : Board d) (k : ℕ) (y : Board d) : 0 ≤ pad x k y :=
  mul_nonneg (rho_pos ..) (rho_pos ..)

theorem pad_cap (x : Board d) (k : ℕ) (y : Board d) :
    pad x k y ≤ (size d k)⁻¹ ^ 2 := by
  rw [sq]
  exact mul_le_mul (rho_cap ..) (rho_cap ..) (rho_pos ..) (inv_nonneg.mpr (size_pos _ _).le)

theorem pad_zero (x : Board d) : pad x 0 = atomAt x := by
  funext y
  have he : x = y ↔ x 0 = y 0 ∧ x 1 = y 1 := (entries d).symm.injective.eq_iff.symm.trans
    (show (entries d).symm x = (entries d).symm y ↔ _ from Prod.mk.injEq .. ▸ Iff.rfl)
  simp [pad,field,rho_zero,atomAt,he,ite_and]
  split_ifs <;> rfl

theorem pad_last (x y : Board d) : pad x (d+1) = pad y (d+1) := by
  funext z; simp only [pad,field,rho_end]

def inner (f h : Signal d) := ∑ i, f i*h i
def action (X Y : Pipes d) := ∑ a, inner (X a) (Y a)
def grad (f : Signal d) : Pipes d := fun a i => f i - f (step a i)
def Current (w : Signal d) (X : Pipes d) := ∀ f, action X (grad f) = inner w f

theorem field_inner (A B C D : Cycle d → ℝ) :
    inner (field A B) (field C D) = (∑ i, A i*C i)*(∑ j, B j*D j) := by
  rw [inner,board_sum,Finset.sum_mul]
  simp only [Finset.mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  change A i * B j * (C i * D j) = _
  ring

theorem shift₀ (i j : Cycle d) : step 0 ![i,j] = ![i+1,j] := by
  funext a; fin_cases a <;> rfl
theorem shift₁ (i j : Cycle d) : step 1 ![i,j] = ![i,j+1] := by
  funext a; fin_cases a <;> rfl

end Sheet

end Crystal
end Plaquette
