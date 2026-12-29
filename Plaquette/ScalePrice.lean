module

public import Plaquette.PowBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Test radius and scale-dependent costs as explicit powers of a lower bound on the square root of K. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Coarse
open scoped Classical
open Polymer Test
open Height hiding flat

variable {n j k d : ℕ} {X Y : Label n} {o x y : Site n} {P Q : Packet n}
    {F : Batch n} {i l : Bool} {t : ℝ}

open Scale
variable {s h b r ρ T U l₀ u₀ : ℝ} {v : State n} {a i₀ m : ℕ}
    {q : ℝ → ℝ} {S : Set ℝ}
variable {E V W C δ : ℝ} {D : Background n} {G : Batch n} {J : ℕ → ℕ}
    {p : ℝ → State n} {x₀ : ℝ}
variable {M B A C₀ : ℝ} {P₀ : ℝ → Batch n}


namespace Choices
open Harmonic Background
variable {a₀ f g : ℝ} {p₁ p₂ : ℤ}

def radius (a : ℝ) := (1000*a)⁻¹
def weight (a : ℝ) := a^(260:ℤ)
def gain (a : ℝ) := a^(-260:ℤ)
def initial (a : ℝ) := a^(-1980:ℤ)
def phase (a : ℝ) := a^(-2004:ℤ)
def tiny (a : ℝ) := a^(-2020:ℤ)
def other (a : ℝ) := a^(-1740:ℤ)
def shift (a : ℝ) := a^(-1:ℤ)
def variation (a : ℝ) := a^(-2000:ℤ)
def unitFee (a : ℝ) := tiny a + multiplierCost * phase a

namespace Big
variable (ha : Big a₀)
include ha

theorem exp_down (m : ℕ) {t : ℝ} (ht : (m:ℝ)*a₀ ≤ t) :
    Cap a₀ (Real.exp (-t)) (-(m:ℤ)) := by
  refine ⟨ha.two,(Real.exp_pos _).le,?_⟩
  rw [Real.exp_neg,zpow_neg,zpow_natCast]
  refine (inv_le_inv₀ (Real.exp_pos t) (pow_pos ha.pos _)).mpr ?_
  exact (pow_le_pow_left₀ ha.pos.le (show a₀ ≤ Real.exp a₀ by linarith [Real.add_one_le_exp a₀]) _).trans
    (by rw [← Real.exp_nat_mul];exact Real.exp_le_exp.mpr ht)

theorem damping (hs : a₀ ≤ s) : Cap a₀ (damp s) (-300) := by
  unfold damp
  rw [neg_mul,neg_div]
  refine ha.exp_down 300 ?_
  have hπ : 1 ≤ Real.pi^2 := one_le_pow₀ (by linarith [Real.two_le_pi])
  have h₀ := pow_le_pow_left₀ ha.pos.le hs 2
  have h₂ := mul_le_mul hπ h₀ (sq_nonneg _) (sq_nonneg _)
  have h₃ := mul_le_mul_of_nonneg_right ha.base ha.pos.le
  norm_num
  linarith [ha.pos]

theorem radius_pos : 0 < radius a₀ := by have := ha.pos;unfold radius;positivity
theorem radius_le : radius a₀ ≤ 1 := by
  rw [radius,inv_le_one₀ (by have := ha.pos; positivity)]
  linarith [ha.two]

theorem width_low (hs : a₀ ≤ s) : 1/10000 ≤ s*(radius a₀/2) := by
  have := ha.pos
  rw [radius];field_simp;linarith

theorem width_high (hs : s ≤ 2*a₀) : s*radius a₀ ≤ 1/500 := by
  have := ha.pos
  rw [radius];field_simp;linarith

theorem self : Cap a₀ a₀ 1 := ⟨ha.two,ha.pos.le,(zpow_one _).symm.le⟩

theorem real_exp : Cap a₀ (Real.exp 1) 1 :=
  ha.const (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9])

theorem axis : Cap a₀ (axisCost (radius a₀)) 5 := by
  rw [axisCost,radius,div_inv_eq_mul,← mul_assoc]
  exact ((ha.const (f:=1000*1000) (by norm_num) (by norm_num) |>.mul ha.self).pow 2).mul ha.real_exp

theorem multiplier : Cap a₀ multiplierCost 1 :=
  ha.const multiplierCost_pos.le (by unfold multiplierCost;linarith [Real.exp_one_lt_d9])

theorem alloc : Cap a₀ (allocCost (radius a₀)) 7 := by
  have hm : Cap a₀ Coarse.rough 1 := ⟨ha.two,Coarse.rough_pos.le,(le_max_right _ _).trans
    (le_trans ha (zpow_one _).symm.le)⟩
  have hp : Cap a₀ (price2 512 (radius a₀)) 4 := by
    rw [price2,radius,div_inv_eq_mul,← mul_assoc]
    exact ((ha.const (by norm_num) (by norm_num)).mul ha.self).pow 2
  exact (ha.power 0 |>.lower (by norm_num : (0:ℝ) ≤ 1) (zpow_zero a₀).symm.le).add
    (((ha.const (by norm_num) (by norm_num)).mul hp).mul hm)

theorem paid : Cap a₀ (chargeUp (radius a₀)) 8 :=
  (ha.const (by norm_num) (by norm_num)).add ha.alloc
theorem force : Cap a₀ (Coarse.force (radius a₀)) 9 := ha.paid.add ha.alloc

theorem unit : Cap a₀ (unitFee a₀) (-2002) :=
  (ha.power _).add (ha.multiplier.mul (ha.power _))
end Big

end Choices

end Coarse
end Plaquette
