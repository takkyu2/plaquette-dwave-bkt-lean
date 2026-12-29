module

public import Plaquette.RoseBlock
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! One-sided limit and symmetric error bounds for mesh-dependent quantities. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Surface
open Tensor
namespace Rose
set_option synthInstance.maxSize 4096


open Filter Topology

def Ceiling (x : ℕ → ℝ) (a : ℝ) := ∃ y : ℕ → ℝ, Tendsto y atTop (𝓝 a) ∧ ∀ᶠ n in atTop, x n ≤ y n

def Margin (x : ℕ → ℝ) (a b : ℝ) := Ceiling (fun n => |x n - a|) b

variable {x y z : ℕ → ℝ} {a b c : ℝ}

theorem Ceiling.weaken (h : Ceiling x a) (hab : a ≤ b) : Ceiling x b := by
  obtain ⟨f,hf,hx⟩ := h
  refine ⟨fun n => f n + (b-a),by simpa using hf.add_const (b-a),?_⟩
  filter_upwards [hx] with n hn
  linarith only [hab,hn]

theorem Ceiling.le (h : Ceiling x a) (hy : Tendsto y atTop (𝓝 b)) (hle : ∀ᶠ n in atTop, y n ≤ x n) :
    b ≤ a := by
  obtain ⟨_,hf,hx⟩ := h
  exact le_of_tendsto_of_tendsto hy hf (by filter_upwards [hle,hx] with _ hu hv using hu.trans hv)

theorem Margin.of_le (hy : Tendsto y atTop (𝓝 a)) (hz : Tendsto z atTop (𝓝 c))
    (hc : c ≤ b) (h : ∀ᶠ n in atTop, |y n - x n| ≤ z n) : Margin x a b := by
  refine Ceiling.weaken (a:=c) ?_ hc
  refine ⟨fun n => z n + |y n - a|,by simpa using hz.add (hy.sub_const a).abs,?_⟩
  filter_upwards [h] with n hn
  rw [abs_sub_comm] at hn
  exact (abs_sub_le _ (y n) _).trans (add_le_add_left hn _)

theorem Margin.sum {E : Type} [Fintype E] {X : E → ℕ → ℝ} {A B : E → ℝ}
    (h : ∀ i, Margin (X i) (A i) (B i)) :
    Margin (fun n => ∑ i, X i n) (∑ i, A i) (∑ i, B i) := by
  unfold Margin Ceiling at h
  choose y hy hh using h
  refine ⟨fun n => ∑ i, y i n,tendsto_finsetSum _ fun i _ => hy i,?_⟩
  filter_upwards [eventually_all.mpr hh] with n hn
  rw [← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => hn i)

theorem Margin.ceiling (h : Margin x a b) : Ceiling (fun n => -x n) (-a + b) := by
  obtain ⟨f,hf,hx⟩ := h
  refine ⟨fun n => -a + f n,hf.const_add _,?_⟩
  filter_upwards [hx] with n hn
  linarith only [(abs_le.mp hn).1]

theorem Margin.positive (h : Margin x a b) (hx : ∀ n, 0 ≤ x n) : -a ≤ b := by
  obtain ⟨f,hf,hf'⟩ := h
  refine ge_of_tendsto hf ?_
  filter_upwards [hf'] with n hn
  linarith only [(abs_le.mp hn).2,hx n]

end Rose
end Surface
end Plaquette
