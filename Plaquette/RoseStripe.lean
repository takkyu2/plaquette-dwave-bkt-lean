module

public import Plaquette.RoseCross
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Two-colour sum rule for any family of edges. -/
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

variable {C : ℝ}


def allowance (B C : ℝ) := C + B*(1+B)*(1+B)

theorem of_parity (i j : Cycle d) (h : i.val % 2 = j.val % 2) : common i j := by
  have hi (x : Cycle d) : x = ((x.val % 2 : ℕ) : Cycle d) +
      (((x.val / 2 : ℕ) : Cycle d)+((x.val / 2 : ℕ) : Cycle d)) := by
    rw [← Nat.cast_add,← Nat.cast_add,show x.val % 2 + (x.val / 2 + x.val / 2) = x.val from by omega,
      ZMod.natCast_zmod_val]
  refine ⟨↑(j.val / 2) - ↑(i.val / 2),?_⟩
  calc
    j = _ := hi j
    _ = _ := by
      rw [← h]
      conv_rhs => lhs; rw [hi i]
      abel

namespace Input

variable (h : Input φ U B C w)

include h

theorem stripe (s : Finset (Cycle d)) (hs : ∀ i ∈ s, ∀ j ∈ s, common i j) :
    sep φ (∑ i ∈ s, near U i) (∑ i ∈ s, near U i) ≤
      allowance B C * (w*w) * Fintype.card S := by
  rcases h.small with hL|hL
  case inr =>
    rw [sep_trivial]
    have hx := h.hc
    have hy := h.hb
    have hw := h.hw
    unfold allowance
    positivity
  rw [sep_eq]
  have hx (r : S) : Cost (h.tests r) ((∑ i ∈ s, near U i) r) ((1+B)*w) := by
    rw [Finset.sum_apply]
    exact (h.tests r).near s h.hw hL
  exact (sub_le_iff_le_add.mpr (by
    unfold allowance
    linarith only [h.near_total s hs,(abs_le.mp (h.diag hx)).1]))

theorem near_mem (s : Finset (Cycle d)) : (∑ i ∈ s, near U i) ∈ h.psd.space :=
  h.psd.space.sum_mem fun i _ => h.psd.edge_mem i

theorem edges (s : Finset (Cycle d)) :
    sep φ (∑ i ∈ s, near U i) (∑ i ∈ s, near U i) ≤
      4 * allowance B C * (w*w) * Fintype.card S := by
  let p (i : Cycle d) := i.val % 2 = 0
  let _ : DecidablePred p := fun i => inferInstanceAs (Decidable (i.val % 2 = 0))
  have ha := h.stripe (s.filter p) fun i hi j hj =>
    of_parity i j (Eq.trans (mem_filter.mp hi).2 (Eq.symm (mem_filter.mp hj).2))
  have hb := h.stripe (s.filter (fun i => ¬ p i)) fun i hi j hj =>
    of_parity i j (by
      have h1 : i.val % 2 ≠ 0 := (mem_filter.mp hi).2
      have h2 : j.val % 2 ≠ 0 := (mem_filter.mp hj).2
      omega)
  rw [← sum_filter_add_sum_filter_not s p]
  exact (h.psd.plus (h.near_mem _) (h.near_mem _)).trans (by linarith only [ha,hb])

end Input

end Rose
end Surface
end Plaquette
