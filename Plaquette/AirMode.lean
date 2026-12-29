module

public import Plaquette.AirMean
public import Plaquette.GateChain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Holomorphic dependence of the electron Laurent coefficients with exponential weights. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Air
open Filter Topology Metric Coarse.Sky
variable {R r B A M L : ℝ} {F G : ℂ → ℂ} {f g : ℝ → ℂ} {x y z : ℂ}
    {u v : ℕ → ℂ → ℂ} {p q : ℕ → ℝ → ℂ}

open Harmonic Beads Seed.Coat
variable {E : Type} [Fintype E] {a : ℝ → Freq E → ℂ} {H : ℝ → (E → ℂ) → ℂ}

theorem mode (h : ∀ t, |t| < R → Laurent (H t) (a t)) (z : E → ℂ)
    (hb : ∀ x, Box R M (fun t => H t (z+irot x))) (k : Freq E) :
    Box R (Real.exp (-(phase k z).re) * M) (fun t => a t k) := by
  classical
  have hw : Waves R M (relative k) (fun t i => Complex.exp (phase i z) * a t i) := by
    refine ⟨fun t ht => (h t ht z).summable,fun x => ?_⟩
    have hh := (Box.const (Complex.exp (-phase k (irot x)))).mul (hb x)
    rw [Complex.norm_exp,Complex.neg_re,phase_im,neg_zero,Real.exp_zero,one_mul] at hh
    exact hh.congr (fun t ht => ((h t ht).slice z k x).tsum_eq.symm)
  have hu := hw.pick (characters k) k (by simp [relative]) (Harmonic.apart k)
  have hh := (Box.const (Complex.exp (-phase k z))).mul hu
  rw [Complex.norm_exp,Complex.neg_re] at hh
  exact hh.congr fun t _ => by simp [← mul_assoc,← Complex.exp_add]

theorem charge [DecidableEq E] (h : ∀ t, |t| < R → Laurent (H t) (a t)) (D : Finset E)
    (hb : ∀ z, band2 z → Box R (M^D.card) (fun t => H t z)) (j : Freq E) :
    Box R (∏ e ∈ D, Cable.toll M (j e)) (fun t => a t (cut D j)) := by
  have hh := mode h (signField j) (fun x => hb _ (sign_band j x)) (cut D j)
  rw [price_phase,mul_comm] at hh
  simpa only [Cable.toll,prod_mul_distrib,prod_const,← Real.exp_sum,neg_mul,sum_neg_distrib] using hh

theorem center {u : ℝ → ℝ} (h : Box R M (fun t => (u t:ℂ))) :
    Box R (Real.exp M) (fun t => (Circle.I (u t) 0:ℂ)) := by
  let H := fun (t : ℝ) (z : Unit → ℂ) => Circle.lamp (u t) (z ())
  have hx (x : Unit → ℝ) : Box R (Real.exp M) (fun t => H t (0+irot x)) := by
    obtain ⟨F,hf,hb⟩ := h
    let w := Circle.wave ((0+irot x) ())
    refine ⟨fun z => Complex.exp (F z * w),
      ⟨(hf.1.mul (differentiableOn_const _)).cexp,fun t ht => by
        dsimp only [H,Circle.lamp,w];rw [hf.2 _ ht]⟩,fun z hz => ?_⟩
    have hw : ‖w‖ ≤ 1 := by
      unfold w Circle.wave
      rw [norm_div]
      have hk := norm_add_le (Complex.exp (irot x ())) (Complex.exp (-irot x ()))
      simp [Complex.norm_exp,irot] at hk
      simp [irot]
      linarith
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans (by
      rw [norm_mul];exact (mul_le_of_le_one_right (norm_nonneg _) hw).trans (hb z hz)))
  have hh := mode (H:=H) (a:=fun t m => (Circle.I (u t) (m ()):ℂ))
    (fun t _ => (Circle.lamp_four _).laurent) 0 hx 0
  simpa [phase_zero] using hh

end Air
end Plaquette
