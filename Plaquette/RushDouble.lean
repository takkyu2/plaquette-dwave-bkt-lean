module

public import Plaquette.RushFee
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Use a second identity from the conjugate trace to put the observable between the extensive insertions. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Charge
open Matrix NormedSpace Filter Topology
open scoped Matrix.Norms.L2Operator ComplexConjugate
variable {ι κ J : Type} [Fintype κ] [DecidableEq κ]
  {A B C D X Y W H : CM κ} {K R a b t u v : ℝ} {s : Bool} {z : ℂ}

variable [Fintype ι] {E A₀ B₀ : ι × Bool → CM κ} {C₀ : ι → CM κ}

variable (h : Kit H E A₀ B₀ C₀ R) {p w p' w' : Bool → ℂ}
include h

theorem Kit.right_error (hh : H.IsHermitian) (ht : Twist H W) (hf : ∀ s, ‖w s‖ ≤ 2)
    (hw : ∀ i, A₀ i * Wᴴ = p i.2 • (Wᴴ * A₀ i)) (hc : ∀ s, w s * (1-p s) = (t:ℂ))
    (X : CM κ) :
    ‖observe H W (X*(test A₀ B₀ C₀ w)ᴴ) - ↑(count ι*t) * observe H W X‖ ≤
      2 * massT H * R^2 * variation E false X := by
  have he := h.error hh (ht.adjoint hh) hf hw hc Xᴴ
  rw [show test A₀ B₀ C₀ w * Xᴴ = (X*(test A₀ B₀ C₀ w)ᴴ)ᴴ by simp,
    ht.reflect hh,ht.reflect hh,h.orbit.reflected] at he
  rw [← norm_star,star_sub,star_mul,Complex.star_def,Complex.conj_ofReal,
    mul_comm _ (↑(count ι*t):ℂ)]
  exact he

omit h in
theorem diagonal_cost (A B C : ℂ) (x : ℝ) :
    |x|^2 * ‖A‖ ≤ ‖C‖ + ‖C-↑x*B‖ + |x| * ‖B-↑x*A‖ := by
  have he (Q : ℂ) : ‖(↑x:ℂ)*Q‖ = |x| * ‖Q‖ := by rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  have hh := norm_sub_norm_le (↑x*B) C
  have ht := norm_sub_norm_le (↑x*A) B
  rw [he,norm_sub_rev] at hh ht
  nlinarith only [hh,mul_le_mul_of_nonneg_left ht (abs_nonneg x)]

end Charge
end Plaquette
