module

public import Plaquette.SkySpan
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A common exponential bound for the central readout and its reciprocal. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Coarse.Sky
open scoped Classical
open Polymer Test
open Height hiding flat

variable {n j k d m : ℕ} {X Y : Label n} {o x y : Site n}
    {P Q : Packet n} {F G : Batch n} {i l : Bool} {t u : ℝ}
    {a s h b r M N ρ E R T U V : ℝ} {z : ℂ} {v : State n} {D₀ : Background n}

variable {S W : Set ℂ} {P₀ Q₀ : ℂ → Packet n} {c : ℂ → ℂ}
    {p : ℂ → Batch n} {f₀ : ℂ → ℂ}

variable {η : ℝ} {w : ℂ → Batch n}

open Choices Scale
variable {W₀ X₀ Y₀ C C₀ : ℝ} {D : Background n} {H B : Batch n}

def wall (n : ℕ) := 1 + 4*(side n:ℝ)^2

theorem norm_bar {z l : ℂ} (hl : ‖l‖ ≤ 4*((side n:ℝ)^2*X₀)) (hx : X₀ ≤ 1)
    (hz : ‖z-1‖ ≤ 1/50) :
    Real.exp (-wall n) ≤ ‖Complex.exp l * z‖ ∧ ‖Complex.exp l * z‖ ≤ Real.exp (wall n) := by
  have ht := abs_norm_sub_norm_le z (1:ℂ)
  rw [norm_one] at ht
  have hv := (abs_le.mp (ht.trans hz))
  have hu := Real.add_one_le_exp 1
  have he := abs_le.mp ((Complex.abs_re_le_norm _).trans
    (hl.trans (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (sq_nonneg _) hx) (by norm_num))))
  rw [norm_mul,Complex.norm_exp]
  constructor
  · rw [wall,neg_add,add_comm,Real.exp_add,Real.exp_neg 1]
    refine mul_le_mul (Real.exp_le_exp.mpr he.1) ?_ (by positivity) (by positivity)
    rw [inv_le_iff_one_le_mul₀ (Real.exp_pos 1)]
    nlinarith
  rw [wall,add_comm,Real.exp_add]
  exact mul_le_mul (Real.exp_le_exp.mpr he.2) (by linarith) (norm_nonneg _) (by positivity)

theorem Leg.base (h₁ : Leg D s h r j k V W₀ X₀ C F H) (hx : X₀ ≤ 1)
    (hh : ‖read k H-1‖ ≤ 1/50) :
    Real.exp (-wall n) ≤ ‖read j F‖ ∧ ‖read j F‖ ≤ Real.exp (wall n) := by
  obtain ⟨l,hl,he,_⟩ := h₁
  rw [he]
  exact norm_bar hl hx hh

theorem Leg.compare (h₁ : Leg D s h r j k V W₀ X₀ C F H) (hc : C ≤ 1/50)
    (hh : ‖read k H-1‖ ≤ 1/50) (hu : ∀ H' : Batch n,
      Sized s (h/2) k r H' W₀ → ‖read k H'-1‖ ≤ 1/50)
    (hg : Sized s (h/2) j r G V) (hm : D.Matches s j F G) :
    ‖read j G / read j F - 1‖ ≤ 1/10 := by
  obtain ⟨x,_,he,ha⟩ := h₁
  obtain ⟨G₁,z,hz,hh',hg₁,_⟩ := ha _ hg hm
  rw [he,hh',mul_comm (Complex.exp z),mul_assoc,mul_div_mul_left _ _ (Complex.exp_ne_zero _)]
  exact log_ratio (hz.trans hc) (hu G₁ hg₁) hh


end Coarse.Sky
end Plaquette
