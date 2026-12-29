module

public import Plaquette.BoughStep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A geometric summation gives Cauchy control uniform in auxiliary fields. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Bough
open Filter Topology Metric Coarse.Sky Arbor
open scoped Classical
variable {n m k d : ℕ} {a b t R V M L q x y z : ℝ} {f g : ℝ → ℝ} {F G : ℂ → ℂ}

variable {α : Type} {u : ℕ → α → ℝ} {I : α → Prop} {A : ℝ}

def Step (A : ℝ) (I : α → Prop) (u : ℕ → α → ℝ) (n : ℕ) :=
  ∀ m, n ≤ m → m ≤ twiceBox n → ∀ s, I s → |u n s-u m s| ≤ A * speed n

def Uniform (I : α → Prop) (u : ℕ → α → ℝ) :=
  ∀ ε, 0 < ε → ∀ᶠ n in atTop, ∀ m, n ≤ m → ∀ s, I s → |u n s-u m s| < ε

theorem double_induct {n : ℕ} (h : ∀ i, k ≤ i → Step A I u i)
    (hb : 0 ≤ b) (he : A = b*(1-ratio)) (hk : k ≤ n) (hm : n ≤ m) (s : α) (hs : I s) :
    |u n s-u m s| + b*ratio*speed m ≤ b*speed n := by
  by_cases h₂ : m ≤ twiceBox n
  · have hv := h n hk m hm h₂ s hs
    rw [he] at hv
    linarith only [hv,mul_le_mul_of_nonneg_left (decreasing hm) (mul_nonneg hb ratio_pos.le)]
  have hx := twice_lt n
  have hv := h n hk (twiceBox n) hx.le le_rfl s hs
  have hw := double_induct (n:=twiceBox n) h hb he (hk.trans hx.le) (by omega : twiceBox n ≤ m) s hs
  rw [twice_speed] at hw
  rw [he] at hv
  linarith only [hv,hw,abs_sub_le (u n s) (u (twiceBox n) s) (u m s)]
termination_by m-n
decreasing_by have := twice_lt n;omega

theorem uniform (ha : 0 ≤ A) (h : ∀ᶠ i in atTop, Step A I u i) : Uniform I u := by
  let b := A/(1-ratio)
  have hh : 0 < 1-ratio := sub_pos.mpr ratio_lt
  have hb : 0 ≤ b := div_nonneg ha hh.le
  have he : A = b*(1-ratio) := (div_mul_cancel₀ _ hh.ne').symm
  obtain ⟨k,hk⟩ := eventually_atTop.1 h
  intro ε hε
  have ht : Tendsto (fun n => b*speed n) atTop (𝓝 0) := by simpa using tends.const_mul b
  filter_upwards [eventually_ge_atTop k,ht.eventually (gt_mem_nhds hε)] with n hn hv m hm s hs
  exact lt_of_le_of_lt ((le_add_of_nonneg_right (mul_nonneg (mul_nonneg hb ratio_pos.le)
    (speed_pos m).le)).trans (double_induct hk hb he hn hm s hs)) hv

theorem Uniform.exists_limit (h : Uniform I u) {s : α} (hs : I s) :
    ∃ y, Tendsto (fun n => u n s) atTop (𝓝 y) := by
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff']
  intro ε hε
  obtain ⟨n,hn⟩ := (h ε hε).exists
  exact ⟨n,fun m hm => by rw [Real.dist_eq,abs_sub_comm];exact hn m hm s hs⟩

end Bough
end Plaquette
