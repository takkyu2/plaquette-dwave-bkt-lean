module

public import Plaquette.RoseBlock
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Convexity for the separated-block bilinear form. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Surface
open Tensor
namespace Rose
set_option synthInstance.maxSize 4096

variable {I : Type} [Fintype I] [DecidableEq I]

variable {d : ℕ} {S : Type} [Fintype S]
open Crystal
open Flow (length length_pos length_card)

variable {φ : Form I} {U : S → Planes I d} {B w : ℝ}


namespace Positive

variable (h : Positive φ U) {X Y : Block S I}

theorem edge_mem (i : Cycle d) : near U i ∈ h.space := h.contains _ _
theorem span_mem (i : Cycle d) : across U i ∈ h.space := h.contains _ _

theorem fault_mem (i : Cycle d) : fault U i ∈ h.space := by
  have he : fault U i = (across U (i+1)-across U i) - (near U (i+half d)-near U i) := by
    funext s
    simp only [fault,across,near,Pi.sub_apply,different,add_sub_cancel_left]
  rw [he]
  exact h.space.sub_mem (h.space.sub_mem (h.span_mem _) (h.span_mem _))
    (h.space.sub_mem (h.edge_mem _) (h.edge_mem _))

include h

theorem plus (hx : X ∈ h.space) (hy : Y ∈ h.space) :
    sep φ (X+Y) (X+Y) ≤ 2*(sep φ X X + sep φ Y Y) := by
  have hp := h.good _ (h.space.sub_mem hx hy)
  simp only [map_sub,map_add,LinearMap.sub_apply,LinearMap.add_apply] at hp ⊢
  linarith only [hp]

theorem minus (hx : X ∈ h.space) (hy : Y ∈ h.space) :
    sep φ (X-Y) (X-Y) ≤ 2*(sep φ X X + sep φ Y Y) := by
  rw [sub_eq_add_neg]
  simpa only [map_neg,LinearMap.neg_apply,neg_neg] using h.plus hx (h.space.neg_mem hy)

theorem avg {J : Type} (s : Finset J) (A : J → Block S I) (ha : ∀ i ∈ s, A i ∈ h.space) :
    sep φ (∑ i ∈ s, A i) (∑ i ∈ s, A i) ≤ s.card * ∑ i ∈ s, sep φ (A i) (A i) := by
  have hp : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, sep φ (A i - A j) (A i - A j) :=
    sum_nonneg fun i hi => sum_nonneg fun j hj => h.good _ (h.space.sub_mem (ha i hi) (ha j hj))
  have he := sum_comm (s:=s) (t:=s) (f:=fun i j => sep φ (A j) (A i))
  simp only [map_sub,LinearMap.sub_apply,sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum,he] at hp
  rw [map_sum (sep φ),LinearMap.sum_apply]
  simp only [map_sum]
  linarith only [hp]

end Positive

end Rose
end Surface
end Plaquette
