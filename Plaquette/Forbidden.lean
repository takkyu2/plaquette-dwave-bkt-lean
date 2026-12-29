module

public import Plaquette.GasMax
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Möbius coefficients of the partition ratio obey the same blocked-set recursion, with a lower-cardinality forcing term. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Polymer
open scoped Classical

variable {α : Type} {G : Contact α} {A B D E U V : Finset α} {x y : α}
variable {d : α → ℝ} {w : α → ℂ}

variable [DecidableEq α]

def quotGas (G : Contact α) (w : α → ℂ) (B A : Finset α) :=
  gas G w (A \ B)/gas G w A

def piece (G : Contact α) (w : α → ℂ) (B A : Finset α) :=
  mob (quotGas G w B) A

@[simp] theorem quotGas_empty (G : Contact α) (w : α → ℂ) (B : Finset α) :
    quotGas G w B ∅ = 1 := by simp [quotGas]

@[simp] theorem piece_empty (G : Contact α) (w : α → ℂ) (B : Finset α) :
    piece G w B ∅ = 1 := by simp [piece]

theorem piece_total (G : Contact α) (w : α → ℂ) (B A : Finset α) :
    ∑ U ∈ A.powerset, piece G w B U = quotGas G w B A := mob_total ..

theorem mob_pass (f : Finset α → ℂ) (c : ℂ) (x : α) (A : Finset α) :
    mob (fun U => if x ∈ U then c*f U else 0) A =
      if x ∈ A then c * (mob f A + mob f (A.erase x)) else 0 := by
  by_cases hx : x ∈ A
  · rw [ite_eq_left hx,← insert_erase hx,mob_insert _ (notMem_erase _ _),
      mob_insert f (notMem_erase _ _),erase_insert (notMem_erase _ _),sub_add_cancel]
    have hh : mob (fun U => if x ∈ U then c*f U else 0) (A.erase x) = 0 :=
      (mob_congr (g:=fun _ => 0) (fun U hu => ite_eq_right
        (fun e => notMem_erase x A (hu e)))).trans (by simp [mob])
    rw [hh,sub_zero]
    simp only [mob,mem_insert_self,ite_true,mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm ..
  rw [ite_eq_right hx]
  exact (mob_congr (g:=fun _ => 0) (fun U hu => ite_eq_right
    (fun e => hx (hu e)))).trans (by simp [mob])

theorem piece_delete (hA : A ⊆ D) (hx : x ∈ B) (G : Contact α) (w : α → ℂ) :
    piece G w B A = piece G w (B.erase x) A -
      if x ∈ A then w x * (piece G w (B ∪ hood G D x) A +
        piece G w (B ∪ hood G D x) (A.erase x)) else 0 := by
  unfold piece
  rw [← mob_pass]
  have he (f g : Finset α → ℂ) : mob f A - mob g A = mob (fun S => f S-g S) A := by
    simp only [mob,mul_sub,sum_sub_distrib]
  rw [he]
  refine mob_congr fun U hu => ?_
  simp only [quotGas,gas_delete (hu.trans hA) hx G w]
  by_cases hy : x ∈ U <;> simp only [hy,ite_true,ite_false,add_div] <;> ring

theorem Sparse.unblocked (h : Sparse G d D) (hw : ∀ x ∈ D, ‖w x‖ ≤ d x)
    (ha : A ⊆ D) (he : A.Nonempty) : piece G w ∅ A = 0 := by
  have hv : piece G w ∅ A = mob (fun _ => 1) A :=
    mob_congr fun U hu => by rw [quotGas,sdiff_empty,div_self (h.nonzero hw (hu.trans ha))]
  rw [hv]
  obtain ⟨x,hx⟩ := he
  rw [← insert_erase hx,mob_insert _ (notMem_erase _ _),sub_self]

end Polymer
end Plaquette
