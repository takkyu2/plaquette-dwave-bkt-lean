module

public import Plaquette.PaintPrice
public import Plaquette.TwinAccount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Real insertions preserving each cell parity commute with the two diagonal gauge transformations. This also applies to the real and imaginary parts of a complex expectation. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Odd
open scoped symmDiff


open Tensor NormedSpace Net
open scoped Matrix.Norms.Operator
variable {κ : Type} {n : ℕ}

structure Quiet [Fintype κ] (p : κ → Site n → Bool) (B : Sq κ) : Prop where
  bound : Bound B 1
  sites : ∀ i j, B i j ≠ 0 → p i = p j

namespace Board
variable (C : Board κ n) [Fintype κ] [DecidableEq κ] {B : Sq κ}

theorem twist_still (hb : Quiet C.p B) (t : Finset (Bond n)) :
    (C.twist t).push B = B := by
  ext i j
  change cz C.p t i * cz C.p t j * B i j = _
  by_cases h : B i j = 0
  · rw [h,mul_zero]
  rw [cz_same (hb.sites i j h),cz_sq,one_mul]

theorem flip_still (hb : Quiet C.p B) (x : Site n) :
    (C.flip x).push B = B := by
  ext i j
  change bit (C.p i x) * bit (C.p j x) * B i j = _
  by_cases h : B i j = 0
  · rw [h,mul_zero]
  rw [hb.sites i j h,bit_sq,one_mul]

variable (s A : Finset (Bond n)) (β : ℝ)
def seen (B : Sq κ) : ℂ := ((exp ((-β) • C.base s) * B).trace : ℂ)
def colored (B : Sq κ) (w : LinkField n) := (exp ((-β) • C.dressed s A w) * liftR B).trace

theorem seen_flip (hb : Quiet C.p B) (x : Site n) :
    C.seen (s ∆ starAt x) β B = C.seen s β B := by
  rw [seen,seen,flip_base,← map_smul,← Signed.push_exp]
  have he (X : Sq κ) : (C.flip x).push X * B = (C.flip x).push (X*B) := by
    rw [map_mul,flip_still C hb]
  rw [he,Signed.traceR]

theorem seen_color (hb : Quiet C.p B) :
    diffAt A (C.colored s A β B) 0 = probe (fun u => C.seen u β B) A s := by
  apply mob_congr
  intro t ht
  have he (X : Sq κ) : (-β) • liftR X = liftR ((-β) • X) := by ext; simp
  have hg (X : Sq κ) : (C.twist t).push X * B = (C.twist t).push (X*B) := by
    rw [map_mul,twist_still C hb]
  rw [colored,corner _ _ _ _ ht,he,← liftR_exp,← liftR_mul,liftR_trace,← map_smul,
    ← Signed.push_exp,hg,Signed.traceR]
  rfl

theorem seen_holo (B : Sq κ) : Differentiable ℂ (C.colored s A β B) := by
  have hd : Differentiable ℂ (C.dressed s A) :=
    (differentiable_const _).add (Differentiable.fun_sum fun f _ =>
      matrix_holo (X:= C.tint s A f) fun i j => (holo_poly C.p f i j A).mul_const _)
  have he : Differentiable ℂ (exp : CM κ → CM κ) := fun M =>
    (exp_analytic (𝕂 := ℂ) M).differentiableAt
  exact (traceLinearMap κ ℂ ℂ).toContinuousLinearMap.differentiable.comp
    ((he.comp (hd.const_smul (-β))).mul_const _)

end Board

variable [Fintype κ] [DecidableEq κ]

theorem quiet_id (p : κ → Site n → Bool) : Quiet p 1 := by
  refine ⟨Bound.one,fun i j h => ?_⟩
  have he : i = j := by by_contra hh; simp [hh] at h
  rw [he]

theorem majorize_test [Nonempty κ] (β : ℝ) {X : CM κ} {B : Sq κ}
    (h : Xᵀ = X) (hb : Bound B 1) :
    ‖(exp ((-β) • X) * liftR B).trace‖ ≤ 2 * (exp ((-β) • real X)).trace := by
  refine (Harmonic.with_pair hb _).trans_eq ?_
  have he : real ((-β) • X) = (-β) • real X := by ext; simp [real]
  rw [split (X := (-β) • X) (by rw [transpose_smul,h]),he,← dbl_exp,dbl_trace,
    ← liftR_exp,liftR_trace,Complex.ofReal_re]

end Odd
end Plaquette
