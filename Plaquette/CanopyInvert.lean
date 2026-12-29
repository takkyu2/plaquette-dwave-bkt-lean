module

public import Plaquette.CanopyBill
public import Plaquette.Glide
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A transverse lattice translation eliminates the zero mode of the imaginary source. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Crystal
open Surface Mirror Tensor
namespace Canopy
set_option synthInstance.maxSize 4096

variable {n d : ℕ} {B : Type} [Fintype B]


def Pay (u : Grid n d → ℝ) (E : ℝ) :=
  ∀ f, 2 * (∑ x, u x * f x) ≤ E + dir f f

theorem gradient (a : Fin n) (u f : Grid n d → ℝ) :
    2 * (∑ x, u x * (f (step a x) - f x)) ≤ (∑ x, u x ^ 2) + dir f f := by
  have he : (∑ x, bondAt f f x (step a x)) ≤ dir f f :=
    single_le_sum (f := fun b => ∑ x, bondAt f f x (step b x))
      (fun _ _ => sum_nonneg (fun _ _ => bond_nonneg _ _ _)) (mem_univ a)
  refine le_trans ?_ (add_le_add le_rfl he)
  rw [Finset.mul_sum,← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  unfold bondAt
  linarith only [sq_nonneg (u x - (f (step a x) - f x))]

theorem invert (u : Grid n d → ℝ) {E : ℝ} (hm : ∑ x, u x = 0) (h : Pay u E) :
    ∃ f, lap f = u ∧ dir f f ≤ E := by
  obtain ⟨f,hf,_⟩ := poisson hm
  have hb := h f
  rw [← hf,lap_apply] at hb
  exact ⟨f,hf,by linarith⟩

theorem odd_source (a : Fin n) (u : Grid n d → ℝ)
    (hu : ∀ x, u (step a x) = -u x) :
    ∃ g, lap g = u ∧ dir g g ≤ (∑ x, u x^2)/4 := by
  apply invert
  · have hx := Equiv.sum_comp (advance a d) u
    change ∑ x, u (step a x) = _ at hx
    simp only [hu,sum_neg_distrib] at hx
    linarith
  intro f
  have hx := Equiv.sum_comp (advance a d) (fun x => u x * f x)
  change ∑ x, u (step a x) * f (step a x) = _ at hx
  simp only [hu,neg_mul,sum_neg_distrib] at hx
  have he := gradient a (fun x => (-1/2:ℝ)*u x) f
  simp only [mul_assoc,mul_sub,mul_pow,sum_sub_distrib,← Finset.mul_sum] at he
  linarith only [he,hx]

end Canopy
end Crystal
end Plaquette
