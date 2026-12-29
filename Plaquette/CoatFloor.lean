module

public import Plaquette.CoatLimit
public import Plaquette.SourceFloor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Uniform lower estimate for all admissible physical error arrays in a sufficiently large torus, at each fixed winding. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Seed
open scoped Classical
open Matrix Finset Test Polymer Coarse
open Height hiding flat
variable {n j k : ℕ} {X Y : Label n} {o x y : Site n} {s h b p q r : ℝ}
    {I J : Flow n} {ψ φ : Face n} {m : Site n → ℤ}

namespace Coat
open Pool Coarse.Choices Harmonic Filter Topology
variable {a z t l d ε : ℝ} {i N M : ℕ} {w : Winding} {π₀ : Picture n}

variable {F H : Errors n} {G : ℤ → ℝ} {A B : Part n} {u v b c : Current n}

open Circuit

def energy (x y : Site n) (w : Winding) := Height.cost (Height.field x y w)
def chargeFloor (a : ℝ) (x y : Site n) (w : Winding) :=
  Real.exp (-energy x y w / (2*a^2))

theorem energy_pos (x y : Site n) (w : Winding) : 0 ≤ energy x y w := edge_nonneg _

theorem pay_le (ha : Big a) (hz : z ∈ Theta.interval a) (x y : Site n) (w : Winding) :
    chargeFloor a x y w ≤ ‖pay a z x y w‖ := by
  rw [pay,weight_norm,chargeFloor,energy,Real.exp_le_exp,neg_div,neg_div,neg_le_neg_iff]
  have := ha.pos
  exact div_le_div_of_nonneg_left (energy_pos ..) (by positivity)
    (by gcongr; exact (Theta.Width.root_mem ha hz).1)

def Fair (a : ℝ) (x y : Site n) (F H : Errors n) :=
  Inputs F ∧ budget a F ∧ Symm F ∧ Inputs H ∧ budget a H ∧ Common x y F H

def Goes (n : ℕ) (a : ℝ) (w : Winding) :=
  ∀ (x y : Site n) (F H : Errors n), (x=y ∨ 13440000 ≤ R (x-y)) → Fair a x y F H →
    ∃ z ∈ Theta.interval a, Gap (exactSum a H x y w)
      (pay a z x y w * (exactSum a F 0 0 0:ℂ)) (1/10)

theorem eventually_goes (ha : Big a) (w : Winding) :
    ∀ᶠ n : ℕ in atTop, Goes n a w := by
  obtain ⟨k,hk⟩ := ha.dyadic
  have h₁ : 0 ≤ Choices.tiny a := (ha.power (-2020)).pos
  have h₂ : 0 ≤ Choices.other a := (ha.power (-1740)).pos
  filter_upwards [Coarse.calibrated hk.large w h₁ h₂ (show (0:ℝ) < 1/100 by norm_num)]
    with n hn
  obtain ⟨m,hm⟩ := hn
  rintro x y F H hxy ⟨hf,hb,hs,hg,hg',he⟩
  obtain ⟨z,hz,hh⟩ := hf.compare hb hs hk hm le_rfl
  exact ⟨z,hz,(hh x y w H hm.2.2.1 hxy hg hg' he).1⟩

theorem norm_pay (a z : ℝ) (x y : Site n) (w : Winding) :
    pay a z x y w = (↑‖pay a z x y w‖:ℂ) := by
  rw [pay,weight_norm,Complex.ofReal_exp];rfl

theorem Goes.lower (h : Goes n a w) (ha : Big a)
    (hxy : x=y ∨ 13440000 ≤ R (x-y)) (hf : Fair a x y F H)
    (hc : 3/4 ≤ t * exactSum a F 0 0 0) :
    chargeFloor a x y w / 2 ≤ t * exactSum a H x y w := by
  obtain ⟨z,hz,he⟩ := h x y F H hxy hf
  have hw := he.scale (t:ℂ)
  rw [mul_left_comm _ (pay _ _ _ _ _),norm_pay a z x y w,Gap,← Complex.ofReal_mul,
    ← Complex.ofReal_mul,← Complex.ofReal_mul,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg
    (mul_nonneg (norm_nonneg _) (by linarith : 0 ≤ t * exactSum a F 0 0 0))] at hw
  linarith only [(abs_le.mp hw).1,mul_le_mul_of_nonneg_left hc (norm_nonneg (pay a z x y w)),
    pay_le ha hz x y w,norm_nonneg (pay a z x y w)]

end Coat

end Seed
end Plaquette
