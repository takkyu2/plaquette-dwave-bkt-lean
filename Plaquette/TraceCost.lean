module

public import Plaquette.HeatWord
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Closed absolute convex span of normalized heat words.
Its definition by linear tests is stable under products and limits. -/
@[expose] public section
noncomputable section
open Matrix Finset NormedSpace
namespace Plaquette
open scoped Matrix.Norms.L2Operator
namespace Lattice
open Tensor Local


variable {κ : Type} [Fintype κ] [DecidableEq κ]

namespace Time


open Filter Topology

structure Estimate (H : Sq κ) (t a : ℝ) (X : Sq κ) : Prop where
  nonneg : 0 ≤ a
  test : ∀ (f : Sq κ →ₗ[ℝ] ℝ) {c : ℝ}, 0 ≤ c →
    (∀ Y, Segment H t Y → |f Y| ≤ c) → |f X| ≤ a*c

namespace Estimate
variable {H X Y : Sq κ} {s t a b : ℝ}

theorem of_segment (h : Segment H t X) : Estimate H t 1 X :=
  ⟨zero_le_one,fun _ _ _ hf => by rw [one_mul]; exact hf _ h⟩

theorem zero (H : Sq κ) (t : ℝ) : Estimate H t 0 0 :=
  ⟨le_rfl,fun _ _ _ _ => by simp⟩

theorem mono (h : Estimate H t a X) (he : a ≤ b) : Estimate H t b X :=
  ⟨h.nonneg.trans he,fun f _ hc hf =>
    (h.test f hc hf).trans (mul_le_mul_of_nonneg_right he hc)⟩

theorem smul (h : Estimate H t a X) (r : ℝ) : Estimate H t (|r| * a) (r • X) := by
  refine ⟨mul_nonneg (abs_nonneg _) h.nonneg,?_⟩
  intro f c hc hf
  rw [map_smul,smul_eq_mul,abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.test f hc hf) (abs_nonneg r)

theorem neg (h : Estimate H t a X) : Estimate H t a (-X) := by
  refine ⟨h.nonneg,?_⟩
  intro f c hc hf
  rw [map_neg,abs_neg]
  exact h.test f hc hf

theorem plus (hx : Estimate H t a X) (hy : Estimate H t b Y) :
    Estimate H t (a+b) (X+Y) := by
  refine ⟨add_nonneg hx.nonneg hy.nonneg,?_⟩
  intro f c hc hf
  rw [map_add,add_mul]
  exact (abs_add_le _ _).trans (add_le_add (hx.test f hc hf) (hy.test f hc hf))

theorem minus (hx : Estimate H t a X) (hy : Estimate H t b Y) :
    Estimate H t (a+b) (X-Y) := by
  rw [sub_eq_add_neg]
  exact hx.plus hy.neg

theorem times (hx : Estimate H s a X) (hy : Estimate H t b Y) :
    Estimate H (s+t) (a*b) (X*Y) := by
  refine ⟨mul_nonneg hx.nonneg hy.nonneg,?_⟩
  intro f c hc hf
  rw [mul_assoc]
  refine hx.test (f.comp (LinearMap.mulRight ℝ Y)) (mul_nonneg hy.nonneg hc) ?_
  intro U hu
  exact hy.test (f.comp (LinearMap.mulLeft ℝ U)) hc (fun _ hv => hf _ (hu.concat hv))

theorem many {ι : Type} {c : ι → ℝ} {F : ι → Sq κ} {d : Finset ι}
    (h : ∀ i ∈ d, Estimate H t (c i) (F i)) :
    Estimate H t (∑ i ∈ d, c i) (∑ i ∈ d, F i) := by
  refine ⟨sum_nonneg (fun i hi => (h i hi).nonneg),?_⟩
  intro f r hr hf
  rw [map_sum,Finset.sum_mul]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => (h i hi).test f hr hf)

theorem closed {c : ℕ → ℝ} {F : ℕ → Sq κ} (h : ∀ᶠ i in atTop, Estimate H t (c i) (F i))
    (ha : Tendsto c atTop (𝓝 a)) (hx : Tendsto F atTop (𝓝 X)) : Estimate H t a X := by
  refine ⟨ge_of_tendsto ha (h.mono fun _ hh => hh.nonneg),?_⟩
  intro f r hr hf
  exact le_of_tendsto_of_tendsto ((f.continuous_of_finiteDimensional.tendsto _).comp hx).abs
    (ha.mul_const r) (h.mono fun _ hh => hh.test f hr hf)

variable [Nonempty κ]

theorem free (H : Sq κ) (ht : 0 ≤ t) : Estimate H t 1 (heat H t) :=
  of_segment (Segment.free H ht)

theorem insert (H : Sq κ) (hx : ‖X‖ ≤ a) : Estimate H 0 a X := by
  have he := (norm_nonneg X).trans hx
  rcases he.eq_or_lt with h|h
  · subst a
    rw [norm_le_zero_iff.mp hx]
    exact zero _ _
  have ht : ‖a⁻¹ • X‖ ≤ 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos h,inv_mul_le_iff₀ h,mul_one]
    exact hx
  have hu := (of_segment (Segment.mark H ht)).smul a
  rwa [abs_of_pos h,mul_one,smul_inv_smul₀ h.ne'] at hu

theorem trace (h : Estimate H t a X) (hH : H.IsSymm) :
    |X.trace| ≤ a * partition H t :=
  h.test (traceLinearMap κ ℝ ℝ) (positive hH _).le (fun _ hy => hy.bound hH)

theorem trace_ratio (h : Estimate H t a X) (hH : H.IsSymm) :
    |X.trace / partition H t| ≤ a := by
  rw [abs_div,abs_of_pos (positive hH _),div_le_iff₀ (positive hH _)]
  exact h.trace hH

end Estimate

end Time

end Lattice
end Plaquette
