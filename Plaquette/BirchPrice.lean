module

public import Plaquette.BirchScale
public import Plaquette.BirchLog
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Recover the spectral bottom from the dominant eigenvalue of the tilted matrix. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
open Matrix Tensor Filter Topology
open scoped ContDiff
namespace Birch
set_option synthInstance.maxSize 4096

variable {ι : Type} [Fintype ι] {B C D : Sq ι} {x : ι → ℝ} {e : ℝ}

open NormedSpace
open scoped Matrix.Norms.Operator
variable [DecidableEq ι]

variable {A : ℂ → CM ι} {u : ℂ → ℂ} {v : ℂ → ι → ℂ}


variable {κ : Type} [Fintype κ] [DecidableEq κ] {H : ℝ → CM κ}

def TraceEq (H : ℝ → CM κ) (A : ℂ → CM ι) :=
  ∀ β t : ℝ, (exp ((-β) • H t)).trace = (exp (β • A ((t:ℂ)*Complex.I))).trace

theorem price_eq (hz : TraceEq H A) {t : ℝ} (hu : u ((t:ℂ)*Complex.I) = ↑(ray u t))
    (β : ℝ) (hβ : 0 < β) (hh : 1 ≤ ray (scale A u β) t) :
    price (H t) β = -ray u t + -β⁻¹ * Real.log (ray (scale A u β) t) := by
  have he : (exp ((-β) • H t)).trace =
      ↑(Real.exp (β * ray u t)) * scale A u β ((t:ℂ)*Complex.I) := by
    rw [hz β t,separate _ β (ray u t),scale,centered,hu]
  have hn : ray (scale A u β) t ≠ 0 := by linarith
  rw [price,he,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  change -β⁻¹ * Real.log (Real.exp (β * ray u t) * ray (scale A u β) t) = _
  rw [Real.log_mul (Real.exp_pos _).ne' hn,Real.log_exp]
  field_simp
  ring

theorem Branch.low [Nonempty ι] (h : Branch A (col x) e u v) (h₀ : A 0 = liftR B)
    (hb : Top B x e) (ha : Differentiable ℂ A) (hp : Physical A) (hz : TraceEq H A) :
    ∀ᶠ t : ℝ in 𝓝 0, Tendsto (price (H t)) atTop (𝓝 (-ray u t)) := by
  obtain ⟨R,hR⟩ := h.uniform h₀ hb ha
  filter_upwards [ray_limit.eventually hR,h.real_lower hb.complex.norm hp] with t ht he
  apply small_error (R:=Real.log R)
  intro β hβ
  have hm : ray (scale A u β) t ≤ R :=
    (Complex.re_le_norm _).trans (ht β hβ.le)
  have hl := he.2 β
  have hd := Real.log_le_log (by linarith : 0 < ray (scale A u β) t) hm
  rw [price_eq hz he.1 β hβ hl,add_sub_cancel_left,abs_mul,abs_neg,abs_inv,
    abs_of_pos hβ,abs_of_nonneg (Real.log_nonneg hl),← div_eq_inv_mul]
  exact div_le_div_of_nonneg_right hd hβ.le

end Birch
end Plaquette
