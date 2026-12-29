module

public import Plaquette.Deviation
public import Plaquette.CellPole
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Exact counting of the off-diagonal spin costs in a layer of the crystal. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
open scoped Matrix.Norms.L2Operator
namespace Crystal
open Tensor Local Plaquette.Lattice Mirror
set_option synthInstance.maxSize 4096


variable {n d M : ℕ}


namespace Sheet
variable {κ : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ]
    (G : Net κ (Piece n d 64) (Strut n d 64))
    (hl : ∀ e, G.left e = start e) (hr : ∀ e, G.right e = finish e)
    (ho : ∀ i, G.odd i = negative i.1)
    {μ : Sq κ →ₗ[ℝ] ℝ}

def wire (μ : Sq κ →ₗ[ℝ] ℝ) (x y : Grid n d) (e : Strut n d 64) :=
  if x = y then 0 else |μ (G.coCost (inside64 x) (inside64 y) e)|

omit [Nonempty κ] in
theorem wire_zero {x y : Grid n d} {e : Strut n d 64}
    (hp : e ∉ G.touch (inside64 x) ∨ e ∉ G.touch (inside64 y)) :
    wire G μ x y e = 0 := by
  rw [wire]
  split
  · rfl
  rcases hp with hp|hp
  · rw [G.coCost_on _ _ hp,map_zero,abs_zero]
  rw [G.missed _ _ hp,map_zero,abs_zero]

include hl hr in
omit [Nonempty κ] in
theorem inner_zero (x y z : Grid n d) (k : Pair 64) :
    wire G μ x y (inRod z k) = 0 := by
  by_cases h : x = y
  · simp [wire,h]
  apply wire_zero
  simp only [inside_touch G hl hr]
  grind

include hl hr ho

theorem wire_fee (h : Law μ) (x y z : Grid n d) (a : Fin n) (i : Fin 64) :
    wire G μ x y (outRod a z i) ≤
      (if z = x then (if y = step a z then 57 else 0) else 0) +
      (if z = previous a x then (if y = z then 57 else 0) else 0) := by
  by_cases hc : ¬(outRod a z i ∈ G.touch (inside64 x) ∧ outRod a z i ∈ G.touch (inside64 y))
  · rw [wire_zero G (not_and_or.mp hc)]
    repeat' split <;> norm_num
  have hu (w : Grid n d) :
      ¬(G.left (outRod a z i) ∈ inside64 w ∧ G.right (outRod a z i) ∈ inside64 w) := by
    simp only [hl,hr,outRod,start,finish,inside64_iff]
    exact fun he => step_ne a z (he.2.trans he.1.symm)
  have hp : G.p (outRod a z i) ≠ G.q (outRod a z i) := by
    simp only [Net.p,Net.q,hl,hr,ho,outRod,start,finish]
    exact negative_step z a
  have hh := (h.bound _).trans (G.across_cost hp (hu x) (hu y))
  simp only [not_not,Net.in_touch,hl,hr,outRod,start,finish,inside64_iff] at hc
  have ht : step a z = x ↔ z = previous a x :=
    ⟨fun e => (previous_step a z).symm.trans (congrArg (previous a) e),
      fun e => (congrArg (step a) e).trans (step_previous _ _)⟩
  rw [wire]
  split
  · repeat' split <;> norm_num
  refine hh.trans ?_
  split_ifs <;> first | norm_num; done | grind

theorem wire_sum (h : Law μ) (x : Grid n d) :
    (∑ y, ∑ e, wire G μ x y e) ≤ 7296*n := by
  have ht (y : Grid n d) :
      (∑ e, wire G μ x y e) = ∑ a, ∑ z, ∑ i, wire G μ x y (outRod a z i) := by
    rw [Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type]
    have he : (∑ z, ∑ k, wire G μ x y (inRod z k)) = 0 := by
      simp only [inner_zero G hl hr,sum_const_zero]
    simp only [Fintype.sum_prod_type]
    rw [show (∑ z, ∑ k, wire G μ x y (.inl (z,k))) = 0 from he,zero_add]
  simp only [ht]
  refine (sum_le_sum fun y _ => sum_le_sum fun a _ => sum_le_sum fun z _ =>
    sum_le_sum fun i _ => wire_fee G hl hr ho h x y z a i).trans ?_
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,← Finset.mul_sum,
    sum_add_distrib,sum_ite_eq',mem_univ,ite_true]
  rw [sum_comm,sum_comm (f := fun y a => if y = previous a x then (57:ℝ) else 0)]
  simp
  linarith

end Sheet

end Crystal
end Plaquette
