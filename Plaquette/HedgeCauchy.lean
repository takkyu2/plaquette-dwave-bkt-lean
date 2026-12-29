module

public import Plaquette.HedgeDiff
public import Mathlib.Analysis.Complex.Liouville
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Cauchy's estimate differentiates a source in any complex direction. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Surface
open Tensor
namespace Hedge
set_option synthInstance.maxSize 4096

variable {I : Type} [Fintype I] [DecidableEq I]


theorem cauchy {M : Book I} {v w : I → ℂ} {A p : ℝ}
    (hp : 0 < p) (h : ∀ z : ℂ, ‖z‖ = p⁻¹ → ‖poly M (v + z • w)‖ ≤ A) :
    ‖poly (act w M) v‖ ≤ A * p := by
  have hd : Differentiable ℂ (fun z : ℂ => poly M (v + z • w)) :=
    fun z => (poly_diff M v w z).differentiableAt
  have hg := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (inv_pos.mpr hp)
    (c := 0) hd.diffContOnCl (fun z hz => h z (by simpa [Metric.mem_sphere] using hz))
  simpa only [(poly_diff M v w 0).deriv,zero_smul,add_zero,div_inv_eq_mul] using hg

theorem second {M : Book I} {u v : I → ℂ} {A p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (h : ∀ x y : ℂ, ‖x‖ = p⁻¹ → ‖y‖ = q⁻¹ → ‖poly M (x • u + y • v)‖ ≤ A) :
    ‖act u (act v M) ∅‖ ≤ A*q*p := by
  rw [← at_zero (act u (act v M))]
  refine cauchy hp (fun x hx => ?_)
  rw [zero_add]
  exact cauchy hq (fun y hy => h x y hx hy)

theorem fourth {M : Book I} {u v w t : I → ℂ} {A p q r s : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hs : 0 < s)
    (h : ∀ x y z a : ℂ, ‖x‖ = p⁻¹ → ‖y‖ = q⁻¹ → ‖z‖ = r⁻¹ → ‖a‖ = s⁻¹ →
      ‖poly M (x • u + y • v + z • w + a • t)‖ ≤ A) :
    ‖act u (act v (act w (act t M))) ∅‖ ≤ A*s*r*q*p := by
  refine second hp hq (fun x y hx hy => ?_)
  exact cauchy hr fun z hz => cauchy hs fun a ha => h x y z a hx hy hz ha

end Hedge
end Surface
end Plaquette
