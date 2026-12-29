module

public import Plaquette.PlumHalf
public import Plaquette.Spin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! Total-spin commutators on the full occupation space. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
open Matrix Tensor Mirror
namespace Nut

variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X]
  {v : X → Bool → I} {H G : Op I}

def Separate (v : X → Bool → I) :=
  ∀ x y s t, v x s = v y t → x = y ∧ s = t

def L (v : X → Bool → I) := spinFlip order v
def N (v : X → Bool → I) (b : Bool) := ∑ x, number (v x b)

def Scalar (v : X → Bool → I) (H : Op I) := ∀ b, Commute (L v b) H

theorem reverse (v : X → Bool → I) (b : Bool) : (L v b)ᵀ = L v (!b) := by
  simp only [L,spinFlip,hop,transpose_sum,transpose_mul,transpose_transpose,Bool.not_not]

theorem annihilate (h : Separate v) (b t : Bool) (x : X) :
    bracket (L v b) (create order (v x t))ᵀ =
      -(if b = t then (create order (v x (!b)))ᵀ else 0) := by
  have he := congrArg Matrix.transpose (flip_bracket order order_injective h (!b) t x)
  change (L v (!b) * create order (v x t) - _ * L v (!b))ᵀ = _ at he
  rw [transpose_sub,transpose_mul,transpose_mul,reverse,Bool.not_not] at he
  rw [bracket,← neg_sub,he]
  split <;> simp

theorem transfer (h : Separate v) (b s t : Bool) (x y : X) :
    bracket (L v b) (hop order (v x s) (v y t)) =
      (if (!b) = s then hop order (v x b) (v y t) else 0) -
      (if b = t then hop order (v x s) (v y (!b)) else 0) := by
  have hd (B C : Op I) : bracket (L v b) (B*C) =
      bracket (L v b) B * C + B * bracket (L v b) C := by
    simp only [bracket,sub_mul,mul_sub,mul_assoc]
    abel
  rw [hop,hd,annihilate h,show bracket (L v b) (create order (v x s)) = _ from
    flip_bracket order order_injective h b s x]
  split_ifs <;> simp [hop,sub_eq_add_neg]

theorem number_rule (h : Separate v) (b s : Bool) (x : X) :
    bracket (L v b) (number (v x s)) =
      (if b = s then -1 else 1 : ℝ) • hop order (v x b) (v x (!b)) := by
  rw [← occupancy order,← hop,transfer h]
  cases b <;> cases s <;> simp

theorem drift (h : Separate v) (b : Bool) :
    bracket (L v b) (N v b - N v (!b)) = (-2:ℝ) • L v b := by
  rw [bracket,mul_sub,sub_mul,sub_sub_sub_comm,N,N]
  simp only [Finset.mul_sum,Finset.sum_mul,← sum_sub_distrib]
  conv_rhs => rw [L,spinFlip,Finset.smul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [← bracket,← bracket,number_rule h,number_rule h]
  cases b <;> simp <;> module

theorem angular (h : Separate v) (b : Bool) :
    bracket (L v b) (L v (!b)) = N v b - N v (!b) := by
  rw [show L v (!b) = ∑ x, hop order (v x (!b)) (v x (!(!b))) from rfl]
  simp only [bracket,N,Finset.mul_sum,Finset.sum_mul,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← bracket,transfer h]
  simp [hop,occupancy]

end Nut
end Plaquette
