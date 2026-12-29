module

public import Plaquette.DiskWalk
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Quantitative sign of the total increment at each multiplication, including the convolution of the two corrections. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Theta
open Filter Topology Real
open Coarse.Choices
open scoped Classical

variable {u v w a b c t x y q s h d r p M N : ℝ} {j k l m : ℤ} {i n L : ℕ}

variable {f g F G : ℤ → ℝ} {S : Set ℝ} {A B : ℝ → ℤ → ℝ} {z : ℝ}


theorem slope_add (s y : ℝ) (n : ℕ) (f g : ℤ → ℝ) :
    Seed.slopeSum s y (band n) (fun i => f i+g i) =
      Seed.slopeSum s y (band n) f + Seed.slopeSum s y (band n) g := by
  simp only [Seed.slopeSum,add_mul,add_div,sum_add_distrib]

theorem slope_scale (s y : ℝ) (n : ℕ) (f : ℤ → ℝ) (x : ℝ) :
    Seed.slopeSum s y (band n) (fun i => x*f i) = x*Seed.slopeSum s y (band n) f := by
  rw [Seed.slopeSum,Seed.slopeSum,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem Small.slope_eq (hf : Small n f) (hi : n ≤ i) (s y : ℝ) :
    Seed.slopeSum s y (band i) f = Seed.slopeSum s y (band n) f := by
  symm
  exact sum_subset (band_mono hi) fun j _ hj => by rw [hf.vanish j hj,zero_mul,zero_mul,zero_div]

theorem touch_gain (ha : Big a) (hq : 0 < q) (hu : q ≤ 1) (ht : q ≤ t) (hw : t ≤ 1/a^2)
    (hs : s ∈ Set.Icc a (2*a)) (hy : y ∈ Set.Icc (1/2:ℝ) 1)
    (hf : price (rate q) i f * mass q ≤ 1/40000) (n : ℕ) :
    1/20000 ≤ Seed.slopeSum s y (band (i+2*(n+1))) (touch i f (step (2*(n+1)) t)) := by
  let N := 2*(n+1)
  have he := slope_price (rate_pos hq).le (ha.pos.trans_le hs.1) hy.1 (i+N) (con i f (step N t))
  have hc := (price_con (rate_pos hq).le i (step_small N t) f).trans
    ((mul_le_mul_of_nonneg_left (step_cost hq hu ht N) (price_nonneg ..)).trans hf)
  unfold touch
  rw [slope_add,(step_small _ _).slope_eq (Nat.le_add_left _ _) s y,step_slope]
  unfold N at he hc
  linarith only [(abs_le.mp he).1,hc,jump_gain ha (hq.trans_le ht) hw hs hy n]

end Theta
end Plaquette
