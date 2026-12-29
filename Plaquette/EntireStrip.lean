module

public import Plaquette.WindMass
public import Plaquette.Response
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A coefficient estimate uniform in the volume from the semiconvexity of the real pressure and a complex strip. -/
@[expose] public section
noncomputable section
open Finset Filter Topology
namespace Plaquette
namespace Harmonic


open Flux

def allowance (p : ℝ) := 2 * Real.exp ((8 + 16*Real.pi)*p)
theorem allowance_pos (p : ℝ) : 0 < allowance p := by unfold allowance; positivity

variable {P I E : Type} [Fintype P] [DecidableEq P] [Fintype I] [Fintype E]
  (c : Cell P I E) (n : ℕ) (k : Option ℕ) (β : ℝ) (i : Bool) {p : ℝ}

def amount (t : ℝ) := (phaseZ c n k β i t).re

def tube_bound (p : ℝ) : Prop :=
  ∀ z : ℂ, |z.im| ≤ 4 →
    ‖phaseZ c n k β i z‖ ≤ Real.exp ((z.im^2/2)*p) * (2 * amount c n k β i z.re)

theorem positive (hk : valid (Mode n P) k) (t : ℝ) : 0 < amount c n k β i t :=
  phaseZ_pos c n k β i hk t

theorem uniform_pressure (hk : valid (Mode n P) k) (hp : 0 ≤ p)
    (hc : lowerCurvature (fun x => Real.log (amount c n k β i x)) p) (t : ℝ) :
    amount c n k β i t ≤ Real.exp ((16*Real.pi)*p) * Z k (H c n) β := by
  have hp' : Function.Periodic (amount c n k β i) (4 * Real.pi) := by
    intro x
    unfold amount phaseZ twistedTrace
    rw [allTrace_period]
  obtain ⟨l,hl,_⟩ := existsUnique_sub_zsmul_mem_Ico
    (show 0 < 4 * Real.pi by positivity) t 0
  have hlt : |t - l • (4 * Real.pi)| ≤ 4*Real.pi := by
    rw [abs_of_nonneg hl.1]
    simpa using hl.2.le
  have hcon : Continuous (fun x => Real.log (amount c n k β i x)) := by
    have hd := (phaseZ_holo c n k β i).continuous
    exact (Complex.continuous_re.comp (hd.comp Complex.continuous_ofReal)).log
      fun x => (phaseZ_pos c n k β i hk x).ne'
  have h := short_step hcon hp (fun x => by rw [hp' x]) hc 0 hlt
  rw [zero_add,hp'.sub_zsmul_eq] at h
  have he := Real.exp_le_exp.mpr
    (show Real.log (amount c n k β i t) ≤ 16*Real.pi*p + Real.log (amount c n k β i 0) by
      nlinarith [mul_le_mul_of_nonneg_right hlt hp])
  rw [Real.exp_log (positive c n k β i hk _),Real.exp_add,Real.exp_log (positive c n k β i hk _)] at he
  have hz : amount c n k β i 0 = Z k (H c n) β := by
    rw [amount,Complex.ofReal_zero,phaseZ_zero,Complex.ofReal_re]
  rwa [hz] at he

theorem uniform_tube (hk : valid (Mode n P) k) (hp : 0 ≤ p)
    (hc : lowerCurvature (fun x => Real.log (amount c n k β i x)) p)
    (ht : tube_bound c n k β i p) (z : ℂ) (hz : |z.im| ≤ 4) :
    ‖phaseZ c n k β i z‖ ≤ allowance p * Z k (H c n) β := by
  have hh := uniform_pressure c n k β i hk hp hc z.re
  refine (ht z hz).trans ?_
  unfold allowance
  rw [add_mul,Real.exp_add]
  have h₁ : z.im^2 / 2 ≤ 8 := by nlinarith [sq_abs z.im,abs_nonneg z.im]
  calc
    _ ≤ Real.exp (8*p) * (2 * (Real.exp (16*Real.pi*p) * Z k (H c n) β)) := by
      have := positive c n k β i hk z.re
      exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h₁ hp))
        (by linarith) (by positivity) (by positivity)
    _ = _ := by ring

theorem coefficient_cost (hk : valid (Mode n P) k) (hp : 0 ≤ p)
    (hc : lowerCurvature (fun x => Real.log (amount c n k β i x)) p)
    (ht : tube_bound c n k β i p) (m : ℤ) :
    |proportion (n:=n) c k β i m| ≤ allowance p * Real.exp (-2*|(m:ℝ)|) := by
  have hz := Z_pos c hk β
  let t : ℝ := if 0 ≤ (m:ℝ) then 2 else -2
  have hm : t*m = 2*|(m:ℝ)| := by
    unfold t
    split
    · rw [abs_of_nonneg (by assumption)]
    rw [abs_of_neg (lt_of_not_ge (by assumption)),neg_mul,mul_neg]
  have hb := (expansion c k β hk i).estimate m t (allowance p * Z k (H c n) β)
    (fun z he => uniform_tube c n k β i hk hp hc ht z (by rw [he]; unfold t; split <;> norm_num))
  rw [hm,Complex.norm_real,Real.norm_eq_abs] at hb
  rw [proportion,abs_div,abs_of_pos hz,div_le_iff₀ hz,neg_mul,Real.exp_neg,← div_eq_mul_inv,
    div_mul_eq_mul_div,le_div_iff₀ (Real.exp_pos _),mul_comm]
  exact hb

end Harmonic
end Plaquette
