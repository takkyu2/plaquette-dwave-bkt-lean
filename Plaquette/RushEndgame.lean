module

public import Plaquette.RushDouble
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Inverse square decay in the product of the box length and the charge phase. -/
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

theorem tally {u v n : ℝ} (hn : 0 ≤ n) (hr : 1 ≤ R) (hv : 0 ≤ v)
    (ht : |t| ≤ 4) (hm : 0 ≤ K) :
    32*K*R^4*n*u + 2*K*R^2*(16*R^2*n*u+8*R^2*n*v) +
        |n*t| * (2*K*R^2*v) ≤ n * (64*K*R^4*(u+v)) := by
  have hr' : 0 ≤ R := by linarith
  have hx : |n*t| * (2*K*R^2*v) ≤ n*4*(2*K*R^4*v) := by
    rw [abs_mul,abs_of_nonneg hn]
    gcongr
    norm_num
  linarith only [hx,show 0 ≤ n*K*R^4*v by positivity]

variable [Nonempty ι] (h : Kit H E A₀ B₀ C₀ R) {p w p' w' : Bool → ℂ}
include h

theorem Kit.tail (hh : H.IsHermitian) (ht : Twist H W) (hs : |t| ≤ 4)
    (hf : ∀ s, ‖w s‖ ≤ 2) (hf' : ∀ s, ‖w' s‖ ≤ 2)
    (hw : ∀ i, A₀ i * W = p i.2 • (W * A₀ i))
    (hw' : ∀ i, A₀ i * Wᴴ = p' i.2 • (Wᴴ * A₀ i))
    (hc : ∀ s, w s * (1-p s) = (t:ℂ)) (hc' : ∀ s, w' s * (1-p' s) = (t:ℂ))
    (X : CM κ) :
    count ι * t^2 * ‖observe H W X‖ ≤ 64 * massT H * R^4 * (‖X‖ + variation E false X) := by
  have hm : 0 ≤ massT H := norm_nonneg _
  have hr : 0 ≤ R := zero_le_one.trans h.low
  have ht₁ := h.error hh ht hf hw hc X
  have ht₂ := h.right_error hh ht hf' hw' hc' (test A₀ B₀ C₀ w * X)
  have ht₃ := ht.twin hh X (h.second hh hf) (h.second hh hf')
  apply (mul_le_mul_iff_right₀ (count_pos ι)).mp
  rw [show count ι * (count ι * t^2 * ‖observe H W X‖) =
    |count ι*t|^2 * ‖observe H W X‖ by rw [sq_abs];ring]
  refine (diagonal_cost _ (observe H W (test A₀ B₀ C₀ w * X))
    (observe H W (test A₀ B₀ C₀ w * X * (test A₀ B₀ C₀ w')ᴴ)) _).trans ?_
  refine (add_le_add (add_le_add ht₃ (ht₂.trans
    (mul_le_mul_of_nonneg_left (h.variation_test hf X) (by positivity))))
    (mul_le_mul_of_nonneg_left ht₁ (abs_nonneg _))).trans ?_
  exact tally (count_nn _) h.low (var_nn ..) hs hm

end Charge
end Plaquette
