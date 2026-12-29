module

public import Plaquette.Crossing
import Mathlib.Tactic.Linarith

/-! Selecting a particular channel in the positive expansion. -/
@[expose] public section
noncomputable section
open Matrix NormedSpace Set
open scoped Kronecker Matrix.Norms.Operator
namespace Plaquette
namespace Mirror
open Tensor

theorem zero_end {f : ℝ → ℝ} {t : ℝ} (ht : 0 < t)
    (hf : Continuous f) (hz : ∀ x ∈ Ioo 0 t, f x = 0) :
    ∀ x ∈ Icc 0 t, f x = 0 := by
  have he : closure (Ioo 0 t) ⊆ {x | f x = 0} :=
    closure_minimal hz (isClosed_eq hf continuous_const)
  rw [closure_Ioo ht.ne] at he
  exact fun _ hx => he hx

variable {ι : Type}

/-- D occurs with a positive coefficient and the remainder still belongs to
the reflection cone. -/
def Contains (B D : Field ι) : Prop :=
  ∃ (c : ℝ) (E : Field ι), 0 < c ∧ Waves ι E ∧ B = c • D + E

variable {B D F : Field ι}

theorem Contains.left {E : Field ι} (h : Contains B D) (he : Waves ι E) :
    Contains (B+E) D := by
  obtain ⟨c,G,hc,hg,rfl⟩ := h
  exact ⟨c,G+E,hc,hg.add he,add_assoc _ _ _⟩

theorem Contains.right {E : Field ι} (h : Contains B D) (he : Waves ι E) :
    Contains (E+B) D := add_comm B E ▸ h.left he

theorem Contains.scale {c : ℝ} (h : 0 < c) (D : Field ι) : Contains (c • D) D :=
  ⟨c,0,h,Waves.zero,(add_zero _).symm⟩

theorem Contains.sum {α : Type} {s : Finset α} {f : α → Field ι}
    (h : ∀ i ∈ s, Waves ι (f i)) {i : α} (hi : i ∈ s) (hd : Contains (f i) D) :
    Contains (∑ j ∈ s, f j) D := by
  classical
  rw [← Finset.add_sum_erase _ _ hi]
  exact hd.left (Waves.sum _ fun j hj => h j (Finset.mem_of_mem_erase hj))

variable [DecidableEq ι] [Fintype ι] (A : Sq ι) (x : ℝ) {t : ℝ}

theorem mark_cont (B F D : Field ι) (t : ℝ) :
    Continuous (fun s => defect (mark A B F D t s) x) := by
  have hh (s y : ℝ) : ContinuousAt (fun u => read (mark A B F D t u) y) s := by
    have h := (re_trace (split_deriv (twin A y) (B y) (D y) (F y) t s)).continuousAt
    simpa only [read,mark,run,Pi.mul_apply,Pi.zero_apply,add_zero] using! h
  exact continuous_iff_continuousAt.mpr fun s => (hh s 0).sub (hh s x)

variable [Nonempty ι]

theorem fixed_first (hB : Waves ι B) (hF : Kernel F) (hD : Waves ι D) (hd : Contains B D)
    (ht : 0 < t) (hz : defect (run A B t * F) x = 0) {s : ℝ} (hs : s ∈ Icc 0 t) :
    defect (mark A B F D t s) x = 0 := by
  obtain ⟨c,E,hc,he,h⟩ := hd
  have hy := zero_end ht (mark_cont A x B F B t) (fun _ => marked_zero A x hB hF hz) s hs
  have hi : mark A B F B t s = c • mark A B F D t s + mark A B F E t s := by
    conv_lhs => unfold mark; arg 1; arg 1; arg 2; rw [h]
    simp only [mark,mul_add,add_mul,mul_smul_comm,smul_mul_assoc]
  rw [hi,defect_add,defect_scale] at hy
  have hg := ((mark_kernel A hB hF he hs).cost x).1
  have hp := ((mark_kernel A hB hF hD hs).cost x).1
  exact le_antisymm (nonpos_of_mul_nonpos_right (by linarith) hc) hp

end Mirror
end Plaquette
