module

public import Plaquette.ThetaOne
public import Plaquette.PatchBill
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A uniform lower bound for the even-electron Villain factor via the one-dimensional Poisson identity. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Angular
open Filter Topology Harmonic Polymer Seed.Coat Coarse.Choices
open scoped Classical ComplexConjugate
variable {n N M : ℕ} {a t : ℝ} {F H : Errors n} {A B S : Part n} {x y z : Site n}
  {j k : Current n} {e : Bond n} {θ : Bond n → ℝ}

def ray (t : ℝ) (k : ℤ) := Complex.exp ((↑((k:ℝ)*t):ℂ)*Complex.I)
theorem ray_norm (t : ℝ) (k : ℤ) : ‖ray t k‖ = 1 := by
  simp [ray,Complex.norm_exp]

def harmonic (a t : ℝ) (k : ℤ) := ray t (k+k) * (base a k:ℂ)

theorem harmonic_hot (a t : ℝ) (k : ℤ) :
    harmonic a t k = Jacobi.hot (Theta.target a/Real.pi) 0 (t/Real.pi) k := by
  simp only [harmonic,base,Theta.bell,ray,Jacobi.hot,Jacobi.piece,Complex.ofReal_exp,
    add_zero,← Complex.exp_add]
  congr 1
  push_cast
  have hp : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  field_simp
  ring

theorem harmonic_sum (ha : Big a) (t : ℝ) : Summable (harmonic a t) := by
  refine Summable.of_norm_bounded (sum_shell (prices ha).1).summable fun k => ?_
  rw [harmonic,norm_mul,ray_norm,one_mul,Complex.norm_real,Real.norm_eq_abs]
  exact base_bound ha _

theorem dual_form (ha : Big a) (t : ℝ) :
    let b := Theta.target a / Real.pi
    let y := t / Real.pi
    ∑' k, harmonic a t k =
      (↑(Jacobi.constant b * ∑' k : ℤ, Real.exp (-Real.pi*(((k:ℝ)-y)^2/b))):ℂ) := by
  intro b y
  have ht := Theta.Width.low_pos ha |>.trans_le (Theta.Width.start ha)
  have hb : 0 < b := div_pos ht Real.pi_pos
  simp_rw [harmonic_hot]
  rw [Jacobi.scalar hb,Complex.ofReal_mul,Complex.ofReal_tsum]
  congr 1
  apply tsum_congr
  intro k
  simp [Jacobi.cold,Jacobi.piece,y,b,Complex.ofReal_exp]

end Angular
end Plaquette
