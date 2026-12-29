module

public import Plaquette.ArborMatch
public import Plaquette.CloudTaylor
public import Plaquette.AirUltra
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Differences of logarithmic pressures on the real axis without branch choices on the boundary. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Bough
open Filter Topology Metric Coarse.Sky Arbor
open scoped Classical
variable {n m k d : ℕ} {a b t R V M L q x y z : ℝ} {f g : ℝ → ℝ} {F G : ℂ → ℂ}

def Sample (R M q : ℝ) (f : ℝ → ℝ) :=
  ∀ t : ℝ, 0 < t → t < R/2 → |f t - f 0 - t*q| ≤ 32*M*t^2/R^2

theorem shelf (hr : 0 < R) (hm : 0 < M)
    (hd : DifferentiableOn ℂ F (disk R)) (h₀ : F 0 = 0)
    (hu : ∀ z ∈ disk R, (F z).re ≤ M) (hre : Cloud.RealGerm F) :
    Cloud.Shelf F (R/2) (2*M) := by
  refine ⟨hd.mono (ball_subset_ball (by linarith : R/2 ≤ R)),fun z hz => ?_,hre⟩
  have he := mem_ball_zero_iff.mp hz
  have hv : z ∈ disk R := mem_ball_zero_iff.mpr (by linarith)
  have h₁ : Set.MapsTo F (Metric.ball 0 R) {z | z.re ≤ M} := fun _ hx => hu _ hx
  exact (Complex.borelCaratheodory_zero hm hd h₁ hr hv h₀).trans
    ((div_le_iff₀ (by linarith : 0 < R-‖z‖)).mpr
      (mul_le_mul_of_nonneg_left (by linarith) (by positivity)))

theorem shelf_sample (hr : 0 < R) (hv : 0 < V) (hs : Cloud.Shelf F (R/2) (2*(M*V)))
    (h₀ : F 0 = 0) (hh : ∀ t : ℝ, |t| < R → (F t).re = (f t - f 0)*V) :
    Sample R M ((deriv F 0).re/V) f := by
  intro t ht htr
  have hm : (t:ℂ) ∈ disk (R/2) := mem_ball_zero_iff.mpr
    (by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht];exact htr)
  have hb := ((hs.next (half_pos hr)).next (half_pos hr)).bound _ hm
  let G := dslope (dslope F 0) 0
  have he : (t:ℂ)^2*G t = F t - t*deriv F 0 := by
    rw [sq,mul_assoc,show (t:ℂ)*G t = _ from Cloud.dz (dslope F 0) _,mul_sub,
      Cloud.dz,h₀,sub_zero,dslope_same]
  have hx := congrArg Complex.re he
  simp only [← Complex.ofReal_pow,Complex.re_ofReal_mul,Complex.sub_re,
    hh t (by rw [abs_of_pos ht];linarith)] at hx
  rw [show f t-f 0-t*((deriv F 0).re/V)=t^2*(G t).re/V by rw [hx];field_simp,
    abs_div,abs_of_pos hv,abs_mul,abs_of_nonneg (sq_nonneg t)]
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    ((Complex.abs_re_le_norm _).trans hb) (sq_nonneg t)) hv.le).trans_eq (by field_simp;ring)

end Bough
end Plaquette
