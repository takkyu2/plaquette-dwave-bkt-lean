module

public import Plaquette.Dirichlet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity

/-! Solving the Poisson equation for any zero-sum charge. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Crystal

set_option synthInstance.maxSize 4096


variable {n d : ℕ}


def elliptic (n d : ℕ) : (Grid n d → ℝ) →ₗ[ℝ] (Grid n d → ℝ) where
  toFun f x := lap f x + ∑ y, f y
  map_add' := by
    intro f h; funext x
    simp only [lap,dir,bondAt,Pi.add_apply,add_sub_add_comm,add_mul,Finset.sum_add_distrib]
    abel
  map_smul' := by
    intro c f; funext x
    simp only [lap,dir,bondAt,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,← mul_sub,
      mul_assoc,← Finset.mul_sum,mul_add]

theorem poisson_sum {f w : Grid n d → ℝ} (hw : ∑ x, w x = 0)
    (he : elliptic n d f = w) : ∑ x, f x = 0 := by
  have hh : (∑ x, (lap f x + ∑ y, f y)) = 0 := (congrArg (fun k => ∑ x, k x) he).trans hw
  rw [sum_add_distrib,lap_sum,zero_add,sum_const,nsmul_eq_mul,card_univ] at hh
  exact (mul_eq_zero.mp hh).resolve_left (by positivity)

theorem poisson {w : Grid n d → ℝ} (hw : ∑ x, w x = 0) :
    ∃ f, lap f = w ∧ ∑ x, f x = 0 := by
  have hk : Function.Injective (elliptic n d) := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro f hf
    have h0 := poisson_sum (by simp : ∑ _ : Grid n d, (0:ℝ) = 0) (w := 0) hf
    have hl : ∀ x, lap f x = 0 := by
      intro x
      have hh : lap f x + ∑ y, f y = 0 := congrFun hf x
      rwa [h0,add_zero] at hh
    have hz : dir f f = 0 := by rw [← lap_apply]; simp [hl]
    funext x
    have he : (∑ _i : Grid n d, f x) = 0 :=
      (sum_congr rfl fun i _ => dir_null f hz x i).trans h0
    rw [sum_const,nsmul_eq_mul,card_univ] at he
    exact (mul_eq_zero.mp he).resolve_left (by positivity)
  obtain ⟨f,hf⟩ := (LinearMap.injective_iff_surjective.mp hk) w
  have h := poisson_sum hw hf
  refine ⟨f,?_,h⟩
  funext x
  have hh : lap f x + ∑ y, f y = w x := congrFun hf x
  rwa [h,add_zero] at hh


end Crystal
end Plaquette
