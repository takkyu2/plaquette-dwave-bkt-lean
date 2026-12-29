module

public import Plaquette.SumCost
public import Plaquette.Moment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The edges affected by rotating one molecule. The two directions
of the external edges are counted separately. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
open scoped Matrix.Norms.L2Operator
namespace Crystal
open Tensor Local Plaquette.Lattice Mirror
set_option synthInstance.maxSize 4096


variable {n d M : ℕ}


def inside64 (x : Grid n d) := univ.image (atCell 64 x)

theorem at_inj (x : Grid n d) : Function.Injective (atCell 64 x) :=
  fun _ _ h => congrArg Prod.snd h

@[simp] theorem inside64_iff (x y : Grid n d) (i : Fin 64) :
    (y,i) ∈ inside64 x ↔ y = x := by
  simp [inside64,atCell,eq_comm]

@[simp] theorem inside64_card (x : Grid n d) : (inside64 x).card = 64 := by
  rw [inside64,card_image_of_injective _ (at_inj _),card_univ,Fintype.card_fin]

variable {κ : Type} [Fintype κ] [DecidableEq κ]
variable (G : Net κ (Piece n d 64) (Strut n d 64))
variable (hl : ∀ e, G.left e = start e) (hr : ∀ e, G.right e = finish e)
    (ho : ∀ i, G.odd i = negative i.1)

theorem pole_eq (x : Grid n d) :
    G.pole (inside64 x) = ∑ i, G.east (atCell 64 x i) := by
  rw [Net.pole,inside64,sum_image (at_inj _).injOn]

include hl hr in
theorem inside_touch (x y : Grid n d) (k : Pair 64) :
    inRod y k ∈ G.touch (inside64 x) ↔ y=x := by
  simp only [Net.in_touch,hl,hr,inRod,start,finish,inside64_iff,or_self]

include hl hr in
theorem outside_touch (x y : Grid n d) (a : Fin n) (i : Fin 64) :
    outRod a y i ∈ G.touch (inside64 x) ↔ y=x ∨ y=previous a x := by
  simp only [Net.in_touch,hl,hr,outRod,start,finish,inside64_iff]
  have ht : step a y = x ↔ y = previous a x :=
    ⟨fun h => (previous_step a y).symm.trans (congrArg (previous a) h),
      fun h => (congrArg (step a) h).trans (step_previous _ _)⟩
  rw [ht]

include hl hr ho

theorem next_fee {μ : Sq κ →ₗ[ℝ] ℝ} (h : Law μ)
    (x y : Grid n d) (a : Fin n) (i : Fin 64) :
    μ (G.cost (inside64 x) (outRod a y i)) ≤
      (if y = x then 57 else 0) + (if y = previous a x then 57 else 0) := by
  by_cases he : outRod a y i ∈ G.touch (inside64 x)
  · have hp : G.p (outRod a y i) ≠ G.q (outRod a y i) := by
      simp only [Net.p,Net.q,hl,hr,ho,outRod,start,finish]
      exact negative_step y a
    have ht : ¬(G.left (outRod a y i) ∈ inside64 x ∧ G.right (outRod a y i) ∈ inside64 x) := by
      simp only [hl,hr,outRod,start,finish,inside64_iff]
      exact fun h => step_ne a y (h.2.trans h.1.symm)
    refine (G.out_cost h _ _ hp ht).trans ?_
    rw [outside_touch G hl hr] at he
    split <;> split <;> first | norm_num; done | tauto
  · rw [G.cost_on _ he,map_zero]
    split <;> split <;> norm_num

theorem external_fee {μ : Sq κ →ₗ[ℝ] ℝ} (h : Law μ) (x : Grid n d) :
    (∑ a, ∑ y, ∑ i, μ (G.cost (inside64 x) (outRod a y i))) ≤ 7296*n := by
  refine (sum_le_sum fun a _ => sum_le_sum fun y _ => sum_le_sum fun i _ =>
    next_fee G hl hr ho h x y a i).trans ?_
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,← Finset.mul_sum,
    sum_add_distrib,sum_ite_eq',mem_univ,ite_true]
  linarith

variable [Nonempty κ] (g β : ℝ)

theorem core_fee (x : Grid n d) :
    (∑ y, ∑ k, G.avg g β (G.cost (inside64 x) (inRod y k))) ≤
      158 * G.avg g β (G.pole (inside64 x) * G.pole (inside64 x)) + 5242 := by
  rw [sum_eq_single_of_mem x (mem_univ _),pole_eq]
  · apply G.cost_sum (G.law g β) (atCell 64 x)
    intro k
    have hp : G.p (inRod x k) = G.q (inRod x k) := by rw [Net.p,Net.q,hl,hr,ho,ho]; rfl
    have he := G.cost_inside g β (inside64 x) _ hp
      (by simp [hl,inRod,start]) (by simp [hr,inRod,finish])
    rw [hl,hr] at he
    exact he
  · intro y _ h
    apply sum_eq_zero
    intro k _
    have he : inRod y k ∉ G.touch (inside64 x) := mt (inside_touch G hl hr _ _ _).mp h
    rw [G.cost_on _ he,map_zero]

theorem full_fee (x : Grid n d) :
    (∑ e, G.avg g β (G.cost (inside64 x) e)) ≤
      158 * G.avg g β (G.pole (inside64 x) * G.pole (inside64 x)) + (5242+7296*n) := by
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  exact (add_le_add (core_fee G hl hr ho g β x) (external_fee G hl hr ho (G.law g β) x)).trans_eq
    (by ring)

end Crystal
end Plaquette
