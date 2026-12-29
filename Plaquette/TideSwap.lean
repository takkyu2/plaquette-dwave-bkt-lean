module

public import Plaquette.TideBoth
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! Exchanging arbitrary repeated odd marks negates the top coefficient. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Surface
open Matrix Tensor Mirror Filter Topology NormedSpace
open scoped Kronecker Matrix.Norms.Operator
namespace Tide
set_option synthInstance.maxSize 4096

variable {I J κ α γ : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype κ] [DecidableEq κ]

open Grove
variable {H : α → Sq κ} {l : List α} {F : I → Duo κ α}

omit [Fintype I] in
theorem swap_order {i j : I} (h : i ≠ j) {o : I → ℕ} (ho : Function.Injective o)
    {s : Fock I} (hi : i ∉ s) (hj : j ∉ s) :
    Wedge.sign o (o ∘ Equiv.swap i j) (insert i (insert j s)) = -1 := by
  let p := o ∘ Equiv.swap i j
  have he (x : I) (hx : x ∈ s) : p x = o x := by
    simp [p,Equiv.swap_apply_of_ne_of_ne (ne_of_mem_of_not_mem hx hi)
      (ne_of_mem_of_not_mem hx hj)]
  have hl : p i = o j := by simp [p]
  have hr : p j = o i := by simp [p]
  have h₀ : Wedge.sign o p s = 1 := by
    refine prod_eq_one fun x hx => prod_eq_one fun y hy => ?_
    simp only [Wedge.inversion,he x hx,he y hy]
    split
    · next hh => exact (lt_asymm hh.1 hh.2).elim
    rfl
  have hp : Function.Injective p := ho.comp (Equiv.swap i j).injective
  have hs : signAt p i s = signAt o j s := by
    rw [Wedge.sign_eq,Wedge.sign_eq,hl]
    exact prod_congr rfl fun x hx => by rw [he x hx]
  have ht : signAt p j s = signAt o i s := by
    rw [Wedge.sign_eq,Wedge.sign_eq,hr]
    exact prod_congr rfl fun x hx => by rw [he x hx]
  have h₁ := Wedge.insertion ho hp hj
  have h₂ := Wedge.insertion ho hp (show i ∉ insert j s by simp [h,hi])
  rw [h₀,mul_one,ht] at h₁
  rw [sign_insert p i hj,hl,hr,hs,← sign_insert o j hi] at h₂
  have h₃ := sign_swap o ho h hi hj
  have hn : signAt o i (insert j s) * signAt o j s ≠ 0 :=
    mul_ne_zero (by simp [signAt]) (by simp [signAt])
  apply mul_right_cancel₀ hn
  rw [neg_one_mul]
  change Wedge.sign o p _ * _ = _
  linear_combination
    (Wedge.sign o p (insert j s) * signAt o j s)*h₂ +
    signAt o j (insert i s)*h₁ + h₃ -
    (Wedge.sign o p (insert i (insert j s))*signAt o i (insert j s)*signAt o j s)*
      (Wedge.sq o p (insert j s))

end Tide
end Surface
end Plaquette
