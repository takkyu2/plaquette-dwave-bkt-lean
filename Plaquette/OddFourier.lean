module

public import Plaquette.PeriodTwo
public import Plaquette.SquareWind
public import Plaquette.WindTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Any odd electron winding is exponentially suppressed. Applying a coefficient projection to the real-axis half-period defect avoids assuming an absence of zeros. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Odd
open scoped symmDiff


open Harmonic Flux
theorem odd_character (j : ℤ) (hj : ¬ Even j) :
    Complex.exp ((↑(2 * Real.pi) : ℂ)*tone j) = -1 := by
  have he : (↑(2 * Real.pi) : ℂ)*tone j = j * ((Real.pi:ℂ)*Complex.I) := by
    push_cast; unfold tone; ring
  rw [he,Complex.exp_int_mul,Complex.exp_pi_mul_I]
  exact (Int.not_even_iff_odd.mp hj).neg_one_zpow

theorem odd_pick {F : ℂ → ℂ} {a : ℤ → ℂ} (h : Wave F a)
    (j : ℤ) (hj : ¬ Even j) (M : ℝ) (hp : ∀ t : ℝ, ‖F ↑(t+2*Real.pi) - F t‖ ≤ M) :
    2 * ‖a j‖ ≤ M := by
  let v := (↑(2*Real.pi) : ℂ)
  let G := fun z => F (z+v) - F z
  have hs : Wave G (fun i => (Complex.exp (v*tone i)-1)*a i) := by
    intro z
    refine ((h (z+v)).sub (h z)).congr_fun fun m => ?_
    rw [add_mul,Complex.exp_add]
    ring
  have he := hs.estimate j 0 M (fun z hz => by
    rw [show z = (↑z.re:ℂ) from Complex.ext rfl (by simpa using hz)]
    unfold G v
    rw [← Complex.ofReal_add]
    exact hp _)
  simpa only [v,zero_mul,Real.exp_zero,one_mul,odd_character j hj,
    show (-1:ℂ)-1 = -2 by norm_num,norm_mul,norm_neg,Complex.norm_ofNat] using he

variable {P I E : Type} [Fintype P] [DecidableEq P] [Fintype I] [Fintype E]
  (c : Cell P I E) (n : ℕ) (β : ℝ) (i : Bool) {p M : ℝ}

theorem real_norm (t s : ℝ) :
    ‖phaseZ c n none β i t - phaseZ c n none β i s‖ =
      |realZ c n β i t - realZ c n β i s| := by
  have he (u : ℝ) : phaseZ c n none β i u = (↑(realZ c n β i u) : ℂ) :=
    Complex.ext rfl (phaseZ_real c n none β i u)
  rw [he,he,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]

theorem odd_relative (hp : 0 ≤ p)
    (hc : lowerCurvature (fun t => Real.log (amount c n none β i t)) p)
    (hM : 0 ≤ M)
    (he : ∀ t, |realZ c n β i (t+2*Real.pi) - realZ c n β i t| ≤ 4*M*realZ c n β i t)
    (j : ℤ) (hj : ¬Even j) :
    |proportion (n:=n) c none β i j| ≤ allowance p * M := by
  have hk : valid (Mode n P) none := by intro j e; contradiction
  have hz := Z_pos c hk β
  have h := odd_pick (expansion c none β hk i) j hj
    (4*M*(Real.exp (16*Real.pi*p)*Z none (H c n) β)) (fun t => by
      rw [real_norm]
      exact (he t).trans (mul_le_mul_of_nonneg_left
        (uniform_pressure c n none β i hk hp hc t) (by positivity)))
  rw [Complex.norm_real,Real.norm_eq_abs] at h
  rw [proportion,abs_div,abs_of_pos hz,div_le_iff₀ hz,allowance]
  have hs : 16*Real.pi*p ≤ (8+16*Real.pi)*p := by linarith
  have ht := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hs)
    (mul_nonneg hM hz.le)
  linarith

end Odd
end Plaquette
