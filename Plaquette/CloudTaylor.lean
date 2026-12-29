module

public import Plaquette.CloudLinear
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Keep the quadratic term real and bound the entire complex cubic remainder. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Cloud
open Filter Topology Metric Coarse.Sky
variable {F f g p : ℂ → ℂ} {x y z : ℂ} {R M A B S t : ℝ} {k n : ℕ}

structure Shelf (f : ℂ → ℂ) (R A : ℝ) : Prop where
  hd : DifferentiableOn ℂ f (disk R)
  bound : ∀ z ∈ disk R, ‖f z‖ ≤ A
  real : RealGerm f

theorem Shelf.next (h : Shelf f R A) (hr : 0 < R) :
    Shelf (dslope f 0) R (2*A/R) := by
  refine ⟨(Complex.differentiableOn_dslope (ball_mem_nhds _ hr)).mpr h.hd,
    fun z hz => Complex.norm_dslope_le_div_of_mapsTo_ball h.hd ?_ hz,h.real.d h.hd hr⟩
  intro y hy
  rw [mem_closedBall,dist_eq_norm_sub,two_mul]
  exact (norm_sub_le ..).trans (add_le_add (h.bound _ hy) (h.bound _ (mem_ball_self hr)))

theorem taylor (h : LogData F f k R M) (hr : 0 < R) (hm : 0 < M) (hz : z ∈ disk (R/2)) :
    ∃ a : ℝ, ∃ b : ℂ, |a| ≤ 32*M/R^2 ∧ ‖b‖ ≤ 128*M/R^3 ∧
      f z = k*z + a*z^2 + b*z^3 := by
  let p := dslope f 0
  let q := dslope p 0
  let r := dslope q 0
  have hs : Shelf f (R/2) (2*M) := ⟨h.smooth.mono
    (ball_subset_ball (by linarith : R/2 ≤ R)),fun _ hx => h.cap hr hm hx,h.real⟩
  have he := half_pos hr
  have h₂ := (hs.next he).next he
  have h₃ := h₂.next he
  have hq : ((q 0).re:ℂ) = q 0 :=
    Complex.ext rfl (by simpa [q,p] using h₂.real.self_of_nhds.symm)
  refine ⟨(q 0).re,r z,?_,?_,?_⟩
  · exact (Complex.abs_re_le_norm _).trans ((h₂.bound _ (mem_ball_self he)).trans_eq (by ring))
  · exact (h₃.bound z hz).trans_eq (by ring)
  have h₄ : f z = z*p z := by rw [show z*p z = _ from dz f z,h.origin,sub_zero]
  have h₅ : p z = z*q z + k := by rw [show z*q z = _ from dz p z,show p 0 = k from h.lin,sub_add_cancel]
  have h₆ : q z = z*r z + q 0 := (sub_eq_iff_eq_add.mp (dz q z).symm)
  rw [h₄,h₅,h₆,hq]
  ring

end Cloud
end Plaquette
