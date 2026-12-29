module

public import Plaquette.ArborDelete
public import Plaquette.JadeAvg
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Symmetric multiplicative bounds for positive angular polynomials and their projections. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Arbor
open Filter Topology Harmonic Polymer Seed.Coat Coarse.Choices Veil Angular
open scoped Classical ComplexConjugate
variable {n N M D : ℕ} {a t b c r : ℝ} {F H : Errors n} {A B S T : Part n} {x y z : Site n}
  {j k : Current n} {e f : Bond n} {θ : Bond n → ℝ}

def Ratio (c r s : ℝ) := r ≤ Real.exp c * s ∧ s ≤ Real.exp c * r

namespace Ratio
variable {s u v d : ℝ}
theorem same (r : ℝ) : Ratio 0 r r := by simp [Ratio]
theorem symm (h : Ratio c r s) : Ratio c s r := ⟨h.2,h.1⟩
theorem step (h : Ratio c r s) (g : Ratio d s u) : Ratio (c+d) r u := by
  rw [Ratio,Real.exp_add]
  refine ⟨h.1.trans ((mul_le_mul_of_nonneg_left g.1 (Real.exp_pos c).le).trans_eq
    (mul_assoc ..).symm),?_⟩
  refine g.2.trans ((mul_le_mul_of_nonneg_left h.2 (Real.exp_pos d).le).trans_eq ?_)
  ring

theorem scale (h : Ratio c r s) (hu : 0 ≤ u) : Ratio c (r*u) (s*u) := by
  rw [Ratio,← mul_assoc,← mul_assoc]
  exact ⟨mul_le_mul_of_nonneg_right h.1 hu,mul_le_mul_of_nonneg_right h.2 hu⟩

theorem increase (h : Ratio c r s) (hr : 0 ≤ r) (hs : 0 ≤ s) (hd : c ≤ d) : Ratio d r s :=
  ⟨h.1.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hd) hs),
    h.2.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hd) hr)⟩

theorem log (h : Ratio c r s) (hr : 0 < r) (hs : 0 < s) :
    |Real.log r - Real.log s| ≤ c := by
  have h₁ := Real.log_le_log hr h.1
  have h₂ := Real.log_le_log hs h.2
  rw [Real.log_mul (Real.exp_pos _).ne' hs.ne',Real.log_exp] at h₁
  rw [Real.log_mul (Real.exp_pos _).ne' hr.ne',Real.log_exp] at h₂
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem transfer {X : Type} [AddCommGroup X] [Module ℝ X] {L : Mean X}
    (h : Helps L) {p q : X → ℂ} (hh : ∀ x, Ratio c (p x).re (q x).re) :
    Ratio c (L p).re (L q).re := by
  have aux (f g : X → ℂ) (a : ∀ x, (f x).re ≤ Real.exp c * (g x).re) :
      (L f).re ≤ Real.exp c * (L g).re := by
    have hp := h ((Real.exp c:ℂ) • g - f) (fun x => by
      rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Complex.sub_re,Complex.re_ofReal_mul]
      exact sub_nonneg.mpr (a x))
    rw [map_sub,map_smul,smul_eq_mul,Complex.sub_re,Complex.re_ofReal_mul] at hp
    exact sub_nonneg.mp hp
  exact ⟨aux p q (fun x => (hh x).1),aux q p (fun x => (hh x).2)⟩

end Ratio

end Arbor
end Plaquette
