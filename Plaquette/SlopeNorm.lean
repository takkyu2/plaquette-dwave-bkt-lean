module

public import Plaquette.LaceLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Uniform convergence and boundedness on lines through arbitrary base points. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Slope
open Filter Topology
set_option synthInstance.maxSize 4096
variable {X : Type} {F H : ℕ → X → ℝ → ℝ} {g h : X → ℝ → ℝ} {m : ℕ} {b : ℝ}

structure Level (F : ℕ → X → ℝ → ℝ) (g : X → ℝ → ℝ) : Prop where
  bound : ∃ C : ℝ, 0 < C ∧ ∀ x t, |g x t| ≤ C
  close : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x t, |F n x t - g x t| ≤ ε

theorem via (x y : ℝ) : |x| ≤ |x-y| + |y| := by
  simpa only [sub_add_cancel] using abs_add_le (x-y) y

theorem Level.top (hf : Level F g) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ x t, |F n x t| ≤ C := by
  obtain ⟨a,ha,hb⟩ := hf.bound
  refine ⟨1+a,by positivity,?_⟩
  filter_upwards [hf.close 1 zero_lt_one] with n hn x t
  exact (via ..).trans (add_le_add (hn x t) (hb x t))

theorem Level.lower (hf : Level F g) (hb : 0 < b) (hg : ∀ x t, b ≤ g x t) :
    ∀ᶠ n in atTop, ∀ x t, b/2 ≤ F n x t := by
  filter_upwards [hf.close (b/2) (by positivity)] with n hn x t
  linarith only [(abs_le.mp (hn x t)).1,hg x t]

theorem Level.sum (hf : Level F g) (hh : Level H h) : Level (F+H) (g+h) := by
  constructor
  · obtain ⟨a,ha,hu⟩ := hf.bound
    obtain ⟨b,hb,hv⟩ := hh.bound
    exact ⟨a+b,by positivity,fun x t => (abs_add_le ..).trans (add_le_add (hu x t) (hv x t))⟩
  intro ε he
  filter_upwards [hf.close (ε/2) (by positivity), hh.close (ε/2) (by positivity)] with n h₁ h₂ x t
  simp only [Pi.add_apply,add_sub_add_comm]
  exact (abs_add_le ..).trans ((add_le_add (h₁ x t) (h₂ x t)).trans_eq (add_halves ε))

theorem Level.product (hf : Level F g) (hh : Level H h) : Level (F*H) (g*h) := by
  obtain ⟨a,ha,hu⟩ := hf.bound
  obtain ⟨b,hb,hv⟩ := hh.bound
  constructor
  · refine ⟨a*b,by positivity,fun x t => ?_⟩
    simp only [Pi.mul_apply,abs_mul]
    exact mul_le_mul (hu ..) (hv ..) (abs_nonneg _) ha.le
  intro ε he
  obtain ⟨c,hc,hw⟩ := hh.top
  filter_upwards [hw,hf.close (ε/2/c) (by positivity),
    hh.close (ε/2/a) (by positivity)] with n hn h₁ h₂ x t
  simp only [Pi.mul_apply]
  rw [show F n x t * H n x t - g x t*h x t =
    (F n x t-g x t)*H n x t + g x t*(H n x t-h x t) by ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul]
  apply le_trans (add_le_add (mul_le_mul (h₁ x t) (hn x t) (abs_nonneg _) (by positivity))
    (mul_le_mul (hu x t) (h₂ x t) (abs_nonneg _) ha.le))
  rw [div_mul_cancel₀ _ hc.ne',mul_div_cancel₀ _ ha.ne',add_halves]

end Slope
end Plaquette
