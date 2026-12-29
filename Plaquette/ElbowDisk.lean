module

public import Plaquette.ElbowPoly
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! A volume-independent activity radius for marks with fixed displacement. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Elbow
open Filter Topology Harmonic Seed.Coat Coarse.Choices Polymer Veil Arbor
open scoped Classical
variable {n d D i : ℕ} {a b r t : ℝ} {x y : Site n} {e f : Bond n}
  {A B S T : Part n} {u v j : Current n}
variable {p q : Mark n} {P Q : Group n} {l : Form}
variable {F : Family n}

open Stem (basePrice price_one marked Pin marked_bound)
def price (b : ℝ) (l : Form) :=
  (2*basePrice b)^l.length * Real.exp (4*(l.length:ℝ))
def radius (b : ℝ) (l : Form) := (1/16) / price b l

theorem price_pos (hb : Big b) (l : Form) : 0 < price b l := by
  have h := zero_lt_one.trans_le (price_one hb)
  unfold price
  positivity
theorem radius_pos (hb : Big b) (l : Form) : 0 < radius b l :=
  div_pos (by norm_num) (price_pos hb l)

theorem path_bound (ha : Big a) (hab : a ≤ b) (hf : ∀ X, Pin a b (F X))
    (hp : P ⊆ available l A) (u : Current n) (z : ℂ) (hz : ‖z‖ < radius b l) :
    ‖marked a (F (marks l P)) A (u + shift l P) (used l P) * z ^ P.card‖ ≤
      (1/16:ℝ)^P.card * ((6*Cable.reserve b)^A.card * Fog.decay A u) := by
  have hb := ha.trans hab
  have hr := Cable.reserve_pos hb
  have hu := (lt_div_iff₀ (price_pos hb l)).mp hz
  have he : (2*basePrice b)^(used l P).card ≤ ((2*basePrice b)^l.length)^P.card := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by linarith [price_one hb]) (used_bound ..)
  rw [norm_mul,norm_pow]
  have hm := marked_bound ha hab (hf (marks l P)) (allowed.mp hp) (u+shift l P)
  have hw := shift_decay l A P u
  have hh := hm.trans (mul_le_mul he (mul_le_mul_of_nonneg_left hw (by positivity))
    (mul_nonneg (by positivity) (Fog.decay_pos ..).le) (by have := price_one hb;positivity))
  refine (mul_le_mul_of_nonneg_right hh (pow_nonneg (norm_nonneg z) _)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (mul_nonneg (norm_nonneg z) (price_pos hb l).le) hu.le _)
    (mul_nonneg (by positivity) (Fog.decay_pos ..).le))
  rw [price,mul_pow ‖z‖,mul_pow ((2*basePrice b)^l.length)]
  exact le_of_eq (by ring)

theorem mark_sum (l : Form) (A : Part n) :
    ∑ P ∈ (available l A).powerset, (1/16:ℝ)^P.card ≤ 2^A.card := by
  have hh := prod_one_add (available l A) (f:=fun _ => (1/16:ℝ))
  simp only [prod_const] at hh
  rw [← hh]
  refine (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 1+1/16) (active_bound l A)).trans ?_
  rw [pow_mul]
  exact pow_le_pow_left₀ (by positivity) (by norm_num) _

theorem poly_bound (ha : Big a) (hab : a ≤ b) (hf : ∀ X, Pin a b (F X))
    {z : ℂ} (hz : ‖z‖ < radius b l) (A : Part n) (u : Current n) :
    ‖poly a l F z A u‖ ≤ (12*Cable.reserve b)^A.card * Fog.decay A u := by
  have hr := Cable.reserve_pos (ha.trans hab)
  refine (norm_sum_le ..).trans ((sum_le_sum fun _ h => path_bound ha hab hf
    (mem_powerset.mp h) u z hz).trans ?_)
  rw [← sum_mul]
  refine (mul_le_mul_of_nonneg_right (mark_sum l A) (mul_nonneg
    (by positivity) (Fog.decay_pos ..).le)).trans_eq ?_
  rw [← mul_assoc,← mul_pow,show 2*(6*Cable.reserve b)=12*Cable.reserve b by ring]

end Elbow
end Plaquette
