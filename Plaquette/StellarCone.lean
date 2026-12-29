module

public import Plaquette.StellarRow
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! Weighted diagonal dominance, with no restriction to a spin sector. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Stellar

abbrev Table := X → X → ℝ

structure Gram (S : Table) : Prop where
  diag : ∀ x, 0 ≤ S x x
  square : ∀ x y u v, 0 ≤ u^2*S x x + v^2*S y y - u*v*(S x y + S y x)

theorem switched_twice (x : X) (a b : Pin) :
    switched (switched x a b) a b = x := by
  ext p
  by_cases h : a = b
  · subst b
    by_cases e : p = a <;> simp [switched,e]
  by_cases e : p = a
  · simp [switched,e,Ne.symm h]
  by_cases d : p = b <;> simp [switched,e,d,Ne.symm h]

def changeWeight (S : Table) (φ : X → ℝ) : Table := fun x y => S x x / φ x * φ y

theorem exchange_cost {S : Table} (g : Gram S) {φ : X → ℝ} (d : ∀ x, 0 < φ x)
    (a b : Pin) :
    ∑ x : X, move (S x) x a b ≤ ∑ x : X, move (changeWeight S φ x) x a b := by
  let e : X ≃ X := ⟨fun x => switched x a b,fun x => switched x a b,
    fun x => switched_twice x a b,fun x => switched_twice x a b⟩
  have hr (T : Table) :
      ∑ x : X, (move (T x) x a b + move (T (e x)) (e x) a b) =
        2 * ∑ x : X, move (T x) x a b := by
    rw [sum_add_distrib,Equiv.sum_comp e (fun x => move (T x) x a b),two_mul]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2 by norm_num)
  rw [← hr,← hr]
  apply sum_le_sum
  intro x _
  by_cases h : x a = x b
  · have q : e x a = e x b := by
      change switched x a b a = switched x a b b
      simp [switched,h]
    simp [move,h,q]
  have q : e x a ≠ e x b := by
    have ne : a ≠ b := fun t => h (congrArg x t)
    change switched x a b a ≠ switched x a b b
    simp [switched,Ne.symm ne,Ne.symm h]
  have ee : switched (e x) a b = x := switched_twice x a b
  simp only [move,ite_eq_right h,ite_eq_right q,ee,changeWeight]
  change S x (e x) + S (e x) x ≤ S x x / φ x * φ (e x) + S (e x) (e x) / φ (e x) * φ x
  have u := d x
  have v := d (e x)
  field_simp
  linarith only [g.square x (e x) (φ (e x)) (φ x)]

end Stellar
end Plaquette
