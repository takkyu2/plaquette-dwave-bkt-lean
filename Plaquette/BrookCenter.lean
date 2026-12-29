module

public import Plaquette.BrookTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Central integral and mass comparison at an interior real minimum. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Brook
open Filter Topology Metric MeasureTheory Cloud
open scoped Interval
variable {f g v u : ℝ → ℂ} {F G : ℂ → ℂ} {x y z c : ℂ} {k n : ℕ}
  {R M A B S T D C d a b t r h p q l : ℝ}

theorem cont (hF : Continuous F) (k : ℕ) : Continuous (wave F k) := by
  unfold wave spin angle
  fun_prop

structure Span (R M r h : ℝ) : Prop where
  pos : 0 < h
  le : h ≤ r
  small : r < R/2
  circle : r ≤ Real.pi
  phase : 128*M/R^3*r^3 ≤ 1/8
  core : 32*M/R^2*h^2 ≤ 1

theorem Span.arc (w : Span R M r h) (hw : Input R M k F) (ht : |t| ≤ r) :
    ‖F (angle t)‖ ≤ 2*(wave F k t).re ∧
      (|t| ≤ h → (F 0).re/6 ≤ (wave F k t).re) := by
  have hp := hw.cost
  have hr := hw.radius
  obtain ⟨hu,hv⟩ := hw.arc (ht.trans_lt w.small) (le_trans (by gcongr) w.phase)
  refine ⟨hu,fun h₁ => hv ?_⟩
  refine le_trans ?_ w.core
  rw [← sq_abs t]
  gcongr

theorem Span.lower (w : Span R M r h) (hw : Input R M k F) (hf : Continuous F) :
    h/3*(F 0).re ≤ (pool (wave F k) r).re := by
  have hi := Complex.continuous_re.comp (cont hf k)
  have hh := w.pos
  have hr := hh.trans_le w.le
  rw [real (cont hf k)]
  have ha : -h ≤ h := by linarith
  refine le_trans ?_ (intervalIntegral.integral_mono_interval (neg_le_neg w.le) ha w.le ?_
    (hi.intervalIntegrable _ _))
  · refine le_trans ?_ (intervalIntegral.integral_mono_on ha
      ((continuous_const (y:=(F 0).re/6)).intervalIntegrable _ _) (hi.intervalIntegrable _ _)
      (fun t ht => (w.arc hw ((abs_le.mpr ht).trans w.le)).2 (abs_le.mpr ht)))
    rw [intervalIntegral.integral_const,smul_eq_mul]
    exact le_of_eq (by ring)
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=-r) (b:=r))] with t ht
  change 0 ≤ (wave F k t).re
  linarith only [(w.arc hw (abs_le.mpr ⟨ht.1.le,ht.2⟩)).1,norm_nonneg (F (angle t))]

theorem Span.insert (w : Span R M r h) (hw : Input R M k F)
    (hf : Continuous F) (hg : Continuous G) (hb : 0 ≤ B)
    (hd : DifferentiableOn ℂ G (Coarse.Sky.disk R))
    (hu : ∀ z ∈ Coarse.Sky.disk R, ‖G z‖ ≤ B*‖F z‖) :
    ‖pool (wave G k) r - G 0 / F 0 * pool (wave F k) r‖ ≤
      4*B/R*r*(pool (wave F k) r).re := by
  have hr := w.pos.trans_le w.le
  have ha : -r ≤ r := by linarith
  have hi : Continuous (fun t => wave G k t - G 0 / F 0 * wave F k t) :=
    (cont hg k).sub ((cont hf k).const_mul _)
  rw [real (cont hf k),pool,pool,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub ((cont hg k).intervalIntegrable _ _)
      (((cont hf k).const_mul (G 0/F 0)).intervalIntegrable _ _),
    ← intervalIntegral.integral_const_mul]
  refine (intervalIntegral.norm_integral_le_integral_norm ha).trans
    (intervalIntegral.integral_mono_on ha (hi.norm.intervalIntegrable _ _)
      (((Complex.continuous_re.comp (cont hf k)).const_mul (4*B/R*r)).intervalIntegrable _ _) ?_)
  intro t ht
  have hm := abs_le.mpr ht
  have hp := hw.radius
  have hz := (w.arc hw hm).1
  refine (hw.ratio hd hu (hm.trans_lt (by linarith [w.small]))).trans ?_
  calc
    _ ≤ 2*B/R*r*(2*(wave F k t).re) := mul_le_mul (by gcongr) hz
        (norm_nonneg _) (by positivity)
    _ = _ := by ring

end Brook
end Plaquette
