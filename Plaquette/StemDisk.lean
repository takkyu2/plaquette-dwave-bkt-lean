module

public import Plaquette.StemPrice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The marked family stays in the original small-activity budget on a disk independent of the torus. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Stem
open Filter Topology Harmonic Seed.Coat Coarse.Choices Polymer Veil Arbor
open scoped Classical
variable {n d D L i : ℕ} {a b r t : ℝ} {x y : Site n} {e f : Bond n}
  {F H : Errors n} {A B S T : Part n} {u v j : Current n}

variable {p q : Mark n} {P Q : Group n}

def price (b : ℝ) (D : ℕ) :=
  (2*basePrice b)^(D+1) * Real.exp (4*(D+1:ℕ))
def radius (b : ℝ) (D : ℕ) := (1/8) / price b D

theorem price_pos (hb : Big b) (D : ℕ) : 0 < price b D := by
  have h := zero_lt_one.trans_le (price_one hb)
  unfold price
  positivity
theorem radius_pos (hb : Big b) (D : ℕ) : 0 < radius b D :=
  div_pos (by norm_num) (price_pos hb D)

theorem path_bound (ha : Big a) (hab : a ≤ b) (hf : Pin a b F)
    (hp : P ⊆ available D A) (u : Current n) (z : ℂ) (hz : ‖z‖ < radius b D) :
    ‖marked a F A (u + shift D P) (used D P) * z ^ P.card‖ ≤
      (1/8:ℝ)^P.card * ((6*Cable.reserve b)^A.card * Fog.decay A u) := by
  have hb := ha.trans hab
  have hr := Cable.reserve_pos hb
  have hu := (lt_div_iff₀ (price_pos hb D)).mp hz
  have he : (2*basePrice b)^(used D P).card ≤ ((2*basePrice b)^(D+1))^P.card := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by linarith [price_one hb]) (used_bound ..)
  rw [norm_mul,norm_pow]
  have hm := marked_bound ha hab hf (allowed.mp hp) (u+shift D P)
  have hw := shift_decay D A P u
  have hh := hm.trans (mul_le_mul he (mul_le_mul_of_nonneg_left hw (by positivity))
    (mul_nonneg (by positivity) (Fog.decay_pos ..).le) (by have := price_one hb;positivity))
  refine (mul_le_mul_of_nonneg_right hh (pow_nonneg (norm_nonneg z) _)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (mul_nonneg (norm_nonneg z) (price_pos hb D).le) hu.le _)
    (mul_nonneg (by positivity) (Fog.decay_pos ..).le))
  rw [price,mul_pow ‖z‖,mul_pow ((2*basePrice b)^(D+1))]
  exact le_of_eq (by ring)

theorem mark_sum (D : ℕ) (A : Part n) :
    ∑ P ∈ (available D A).powerset, (1/8:ℝ)^P.card ≤ 2^A.card := by
  have hh := prod_one_add (available D A) (f:=fun _ => (1/8:ℝ))
  simp only [prod_const] at hh
  rw [← hh]
  refine (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 1+1/8) (active_bound D A)).trans ?_
  rw [pow_mul]
  exact pow_le_pow_left₀ (by positivity) (by norm_num) _

theorem poly_bound (ha : Big a) (hab : a ≤ b) (hf : Pin a b F)
    {z : ℂ} (hz : ‖z‖ < radius b D) (A : Part n) (u : Current n) :
    ‖poly a D F z A u‖ ≤ (12*Cable.reserve b)^A.card * Fog.decay A u := by
  have hr := Cable.reserve_pos (ha.trans hab)
  refine (norm_sum_le ..).trans ((sum_le_sum fun _ h => path_bound ha hab hf
    (mem_powerset.mp h) u z hz).trans ?_)
  rw [← sum_mul]
  refine (mul_le_mul_of_nonneg_right (mark_sum D A) (mul_nonneg
    (by positivity) (Fog.decay_pos ..).le)).trans_eq ?_
  rw [← mul_assoc,← mul_pow,show 2*(6*Cable.reserve b)=12*Cable.reserve b by ring]

end Stem
end Plaquette
