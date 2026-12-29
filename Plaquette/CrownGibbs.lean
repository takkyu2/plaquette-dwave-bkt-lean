module

public import Plaquette.CrownWings
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Exact first moments and pressure of the two-group trial. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Crown
open Filter Topology
variable {t w v u x y r q n γ : ℝ}

open Matrix NormedSpace Tensor
open scoped Matrix.Norms.L2Operator
variable {κ : Type} [Fintype κ] [DecidableEq κ]
  {A C R S Z P Q X Y : Sq κ} {f : Sq κ →ₗ[ℝ] ℝ}

variable {J : Type} [Fintype J] [DecidableEq J] {i j : J}

abbrev Deck (J : Type) := Config J × Config J
abbrev Double (J : Type) := Sq (Deck J)
def pop (J : Type) [Fintype J] : ℝ := Fintype.card J

variable (J)
omit [DecidableEq J] in
theorem pop_pos [Nonempty J] : 0 < pop J := by unfold pop;positivity
omit [DecidableEq J] in
theorem pop_one [Nonempty J] : 1 ≤ pop J := by
  unfold pop;exact_mod_cast Fintype.card_pos (α:=J)

def mean (X : Sq Bool) : Block J := (pop J)⁻¹ • total J X
def bias (t r γ : ℝ) := total J (singleField t r γ)
def trial (t r γ : ℝ) := twin (bias J t r γ)

theorem bias_sym (t r γ : ℝ) : (bias J t r γ).IsSymm := by
  simp only [IsSymm,bias,total_tr,singleField,field,transpose_smul,transpose_add,flat_tr,axial_tr]

theorem trial_sym (t r γ : ℝ) : (trial J t r γ).IsSymm := twin_sym (bias_sym ..)

theorem Pays.assemble {A X : Sq Bool} (hx : Pays A X x) : Pays (total J A) (total J X)
    (pop J * x) := trace_insert J A X hx

theorem Pays.mean [Nonempty J] {A X : Sq Bool} (hx : Pays A X x) :
    Pays (total J A) (Crown.mean J X) x := by
  have hh := (hx.assemble J).scale (pop J)⁻¹
  rw [inv_mul_cancel_left₀ (pop_pos J).ne'] at hh
  exact hh

theorem RingPoint.bill (h : RingPoint t w r γ) :
    (exp (trial J t r γ)).trace = Real.exp (2*pop J * Real.log (mass (t*w))) := by
  rw [trial,twin_trace,bias,trace_total,h.weight,mul_assoc,show (2:ℝ) = ↑(2:ℕ) from by norm_num,Real.exp_nat_mul,pop,
    Real.exp_nat_mul,Real.exp_log (mass_pos _)]

variable (h : RingPoint t w r γ)
include h

theorem RingPoint.up_one : Pays (singleField t r γ) up r := h.thermal _ _ (side_high r γ)
theorem RingPoint.down_one : Pays (singleField t r γ) down r := h.thermal _ _ (side_low r γ)
theorem RingPoint.axial_one : Pays (singleField t r γ) axial γ := h.thermal _ _ (side_axial r γ)

theorem RingPoint.bias_cost : Pays (bias J t r γ) (bias J t r γ) (pop J * (t*w^2)) := by
  have hl := (h.up_one.add h.down_one).scale (1/2)
  have h₀ := ((hl.scale r).add (h.axial_one.scale γ)).scale t
  rw [show r*(1/2*(r+r))+γ*γ=w^2 by linarith only [h.circle]] at h₀
  exact h₀.assemble J

theorem RingPoint.trial_cost :
    Gibbs.avg (trial J t r γ) (trial J t r γ) = 2*pop J*(t*w^2) := by
  have h₀ := h.bias_cost J
  have hl := (h₀.wing false).add (h₀.wing true)
  rw [← two_mul,← mul_assoc] at hl
  exact hl.gibbs (trial_sym ..)

theorem RingPoint.means [Nonempty J] :
    Pays (bias J t r γ) (mean J up) r ∧ Pays (bias J t r γ) (mean J down) r ∧
    Pays (bias J t r γ) (mean J axial) γ :=
  ⟨h.up_one.mean J,h.down_one.mean J,h.axial_one.mean J⟩

end Crown
end Plaquette
