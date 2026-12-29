module

public import Plaquette.FlatBound
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Exponential winding tails for the canonical model, and on the exchange scale for the grand canonical plaquettes. -/
@[expose] public section
noncomputable section
open Finset Filter Topology
namespace Plaquette
namespace Harmonic


open Matrix NormedSpace Flux
set_option synthInstance.maxSize 4096
variable {P I E : Type} [Fintype P] [DecidableEq P] [Fintype I] [Fintype E]
  (c : Cell P I E) (n : ℕ) (k : Option ℕ) (β : ℝ) (i : Bool)

theorem bracket (t s : ℝ) :
    realBox c n k β i t + realBox c n k β i t -
      (realBox c n k β i (t+s) + realBox c n k β i (t-s)) =
    ∑ e : Bond n, (2 - 2 * Real.cos (s*weight i e)) • lamp c n k β i t e := by
  rw [realBox,realBox,realBox,add_add_add_comm,
    add_add_add_comm (dbl (liftR (localGen c k β n))) _ (dbl (liftR (localGen c k β n))) _,
    add_sub_add_left_eq_sub,← sum_add_distrib,← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun e _ => ?_
  simp only [lamp,rotor_pair,sub_smul,two_smul]

theorem bare_curvature (hk : valid (Mode n P) k) (hβ : 0 ≤ β) :
    lowerCurvature (fun x => Real.log (amount c n k β i x)) (bare c β) := by
  let := sector_nonempty hk
  intro t s
  have hx := log_mid (sym_realBox c n k β i t) (sym_realBox c n k β i (t+s))
    (sym_realBox c n k β i (t-s))
  have hl (x : ℝ) : Real.log (exp (realBox c n k β i x)).trace =
      Real.log 2 + Real.log (amount c n k β i x) := by
    rw [real_box_trace,Real.log_mul (by norm_num) (positive c n k β i hk x).ne']
  rw [hl,hl,hl,bracket] at hx
  have hb := Gibbs.avg_le (sym_realBox c n k β i t) (wire_bound c n k β i hβ t s
    (fun e => 2 - 2 * Real.cos (s*weight i e)) (fun e => cos_loss2 _))
  exact le_trans (le_of_eq (by ring)) (hx.trans hb)

theorem bare_strip (hk : valid (Mode n P) k) (hβ : 0 ≤ β) :
    tube_bound c n k β i (bare c β) := by
  let := sector_nonempty hk
  intro z hz
  rw [← spread,← real_box_trace]
  refine (norm_trace _).trans ?_
  rw [outer_symmetric]
  refine Gibbs.endpoint (sym_outerBox c n k β i z.re z.im) (sym_realBox c n k β i z.re)
    (Gibbs.avg_le (sym_outerBox c n k β i z.re z.im) ?_)
  rw [outerBox,realBox,add_sub_add_left_eq_sub,← sum_sub_distrib]
  have he (a : ℝ) (e : Bond n) : a • lamp c n k β i z.re e - lamp c n k β i z.re e =
      (a-1) • lamp c n k β i z.re e := by rw [sub_smul,one_smul]
  simp_rw [he]
  refine wire_bound c n k β i hβ z.re z.im _ ?_
  intro e
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.one_le_cosh _))]
  exact cosh_loss (small hz i e)

theorem winding_bound (hk : valid (Mode n P) k) (hβ : 0 ≤ β) (m : ℤ) :
    |proportion (n:=n) c k β i m| ≤ allowance (bare c β) * Real.exp (-2*|(m:ℝ)|) :=
  coefficient_cost c n k β i hk (by have := budget_nonneg c; unfold bare; positivity)
    (bare_curvature c n k β i hk hβ) (bare_strip c n k β i hk hβ) m

end Harmonic
end Plaquette
