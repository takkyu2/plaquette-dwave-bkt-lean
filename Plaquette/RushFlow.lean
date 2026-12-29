module

public import Plaquette.RushCost
public import Plaquette.RushGron
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A summed fermionic commutator estimate without choosing separated subboxes. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Charge
open Matrix NormedSpace Filter Topology
open scoped Matrix.Norms.L2Operator ComplexConjugate
variable {ι κ J : Type} [Fintype κ] [DecidableEq κ]
  {A B C D X Y W H : CM κ} {K R a b t u v : ℝ} {s : Bool} {z : ℂ}

variable [Fintype J] {E : J → CM κ}

def BoundRate (H : CM κ) (E : J → CM κ) (K : ℝ) :=
  ∀ s Y, variation (fun i => bracket H (E i)) s Y ≤ K * variation E s Y

variable [Nonempty κ]

theorem vary_back (h : H.IsHermitian) (E : J → CM κ) (s : Bool) (Y : CM κ) (t : ℝ) :
    variation (fun i => act H t (E i)) s Y = variation E s (act H (-t) Y) := by
  refine sum_congr rfl fun i _ => ?_
  rw [← act_norm h (-t),kick_time,back]

theorem BoundRate.rise (hh : BoundRate H E K) (h : H.IsHermitian) (hk : 0 ≤ K)
    (s : Bool) (Y : CM κ) (ht : 0 ≤ t) :
    variation (fun i => act H t (E i)) s Y ≤ variation E s Y * Real.exp (K*t) := by
  have hc (i : J) : Continuous (fun u =>
      Complex.I • kick s (act H u (bracket H (E i))) Y) :=
    (continuous_iff_continuousAt.mpr fun u =>
      (kick_speed s H (bracket H (E i)) Y u).continuousAt).const_smul Complex.I
  have hb (t : ℝ) :
      ∑ i, ‖Complex.I • kick s (act H t (bracket H (E i))) Y‖ ≤
      K * ∑ i, ‖kick s (act H t (E i)) Y‖ := by
    simp only [norm_smul,Complex.norm_I,one_mul]
    have hv := hh s (act H (-t) Y)
    rw [← vary_back h,← vary_back h] at hv
    exact hv
  simpa only [variation,act_zero] using gron hk (fun i => kick_speed s H (E i) Y) hc hb ht

omit [Nonempty κ] in
theorem BoundRate.reverse (hh : BoundRate H E K) : BoundRate (-H) E K := by
  intro s Y
  convert hh s Y using 1
  refine sum_congr rfl fun i _ => ?_
  have ha : bracket (-H) (E i) = (-1:ℂ) • bracket H (E i) := by
    simp [bracket,sub_eq_add_neg]
  dsimp only
  rw [ha,kick_scale,norm_smul,norm_neg,norm_one,one_mul]

theorem BoundRate.grow (hh : BoundRate H E K) (h : H.IsHermitian) (hk : 0 ≤ K)
    (s : Bool) (Y : CM κ) (t : ℝ) :
    variation (fun i => act H t (E i)) s Y ≤ variation E s Y * Real.exp (K*|t|) := by
  rcases le_total 0 t with ht|ht
  · rw [abs_of_nonneg ht];exact hh.rise h hk s Y ht
  rw [abs_of_nonpos ht]
  simpa only [act,run,smul_neg,neg_smul,neg_neg] using hh.reverse.rise h.neg hk s Y
    (neg_nonneg.mpr ht)

end Charge
end Plaquette
