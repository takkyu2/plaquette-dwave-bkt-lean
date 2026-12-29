module

public import Plaquette.RushFull
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! An insertion costs the variation of the observable alone. A second insertion has variance of order the number of orbitals. -/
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

variable (h : Kit H E A₀ B₀ C₀ R) {p w : Bool → ℂ}
include h

theorem Kit.error (hh : H.IsHermitian) (ht : Twist H W) (hf : ∀ s, ‖w s‖ ≤ 2)
    (hw : ∀ i, A₀ i * W = p i.2 • (W * A₀ i)) (hc : ∀ s, w s * (1-p s) = (t:ℂ))
    (X : CM κ) :
    ‖observe H W (test A₀ B₀ C₀ w * X) - ↑(count ι*t) * observe H W X‖ ≤
      2 * massT H * R^2 * variation E false X := by
  have hm : 0 ≤ massT H := norm_nonneg _
  have hr : 0 ≤ R := zero_le_one.trans h.low
  rw [h.ward hw hc]
  refine (norm_sum_le ..).trans (le_trans ?_ (le_trans
    (mul_le_mul_of_nonneg_left (h.control X) (by positivity : 0 ≤ 2 * massT H * R))
    (le_of_eq (by ring))))
  rw [variation,Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [norm_mul]
  refine (mul_le_mul (hf _) ((ht.cap hh _).trans
    (mul_le_mul_of_nonneg_left (norm_mul_le ..) hm)) (norm_nonneg _) (by norm_num)).trans ?_
  rw [kick_flip false X]
  have hl := (h.last i.1).1
  simp only [mul_assoc]
  gcongr

theorem Kit.second (hh : H.IsHermitian) (hf : ∀ s, ‖w s‖ ≤ 2) :
    let D := test A₀ B₀ C₀ w
    ‖eval H (D * Dᴴ)‖ ≤ 32 * massT H * R^4 * count ι := by
  intro D
  have he := h.error (w:=w) (p:=fun _ => 1) (t:=0) hh (unit H) hf
    (by intro i;simp) (by intro s;simp) Dᴴ
  rw [unity,unity,mul_zero,Complex.ofReal_zero,zero_mul,sub_zero,h.orbit.reflected] at he
  have hm : 0 ≤ massT H := norm_nonneg _
  exact he.trans ((mul_le_mul_of_nonneg_left (h.test_cost hf).2
    (by positivity : 0 ≤ 2 * massT H * R^2)).trans_eq (by ring))

end Charge
end Plaquette
