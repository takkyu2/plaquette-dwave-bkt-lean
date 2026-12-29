module

public import Plaquette.RushAngle
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A characteristic-function bound through the entire principal interval, for a finite CAR family. -/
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

omit [Fintype ι] in
theorem Charged.reverse (he : Charged E W t) (hw : Twist H W) : Charged E Wᴴ (-t) := by
  intro i
  have ha := congrArg (fun Y => Wᴴ * Y * Wᴴ) (he i)
  rw [Matrix.mul_smul,Matrix.smul_mul,← Matrix.mul_assoc Wᴴ W,hw.2.1,one_mul,
    Matrix.mul_assoc,Matrix.mul_assoc,hw.2.2,mul_one] at ha
  rw [ha,smul_smul,free_cancel,one_smul]

variable [Nonempty κ]
omit [Fintype ι] in
theorem Charged.turned (he : Charged E W t) (hw : Twist H W) (hh : H.IsHermitian) (K : ℝ) :
    Charged (front K H E) W t := by
  intro i
  have hx : W * E i = free (-t) i.2 • (E i * W) := by
    rw [he i,smul_smul,free_cancel,one_smul]
  rw [front,preserve hh hw.1 hx,smul_smul,mul_comm _ (free (-t) _),free_cancel,one_smul]

theorem Fast.tail [Nonempty ι] (h : Fast H E K) (hw : Twist H W)
    (he : Charged E W t) (ht : |t| ≤ Real.pi) (X : CM κ) :
    count ι * t^2 * ‖observe H W X‖ ≤
      64 * massT H * ceiling K ^ 4 * (‖X‖ + variation E false X) := by
  by_cases hn : t=0
  · have hm : 0 ≤ massT H := norm_nonneg _
    have hv := var_nn E false X
    simp only [hn,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_mul]
    positivity
  obtain ⟨C,hc⟩ := h.kit
  have hu : |(-t)| ≤ Real.pi := by rwa [abs_neg]
  exact hc.tail h.herm hw (ht.trans Real.pi_lt_four.le)
    (factor_cap ht rfl) (factor_cap hu (abs_neg t).symm)
    (he.turned hw h.herm K) ((he.reverse hw).turned (hw.adjoint h.herm) h.herm K)
    (factor_eq ht hn t) (factor_eq hu (neg_ne_zero.mpr hn) t) X

end Charge
end Plaquette
