module

public import Plaquette.DiskThird
public import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Restrict an entire test to one complex line. Its first two coefficients come from linear and bilinear forms. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Test
open Height


variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

def Entire (T : V → ℂ) := ∀ u, AnalyticAt ℂ T u
def ray (T : V → ℂ) (u : V) := fun t : ℂ => T (t • u)
def lin (T : V → ℂ) (u : V) := fderiv ℂ T 0 u
def curve (T : V → ℂ) (u : V) := fderiv ℂ (fderiv ℂ T) 0 u u / 2

variable {T : V → ℂ}

theorem ride (u : V) (t : ℂ) : HasDerivAt (fun z : ℂ => z • u) u t := by
  simpa only [one_smul] using (hasDerivAt_id' t).smul_const u

theorem Entire.on_ray (h : Entire T) (u : V) : Differentiable ℂ (ray T u) := by
  intro t
  exact (h _).differentiableAt.comp t (ride u t).differentiableAt

theorem Entire.linear (h : Entire T) (u : V) :
    deriv (ray T u) = fun t : ℂ => fderiv ℂ T (t • u) u := by
  funext t
  exact ((h _).differentiableAt.hasFDerivAt.comp_hasDerivAt t (ride u t)).deriv

theorem Entire.first (h : Entire T) (u : V) : deriv (ray T u) 0 = lin T u := by
  simp only [h.linear,zero_smul,lin]

theorem Entire.second (h : Entire T) (u : V) :
    deriv (deriv (ray T u)) 0 / 2 = curve T u := by
  rw [h.linear]
  have hh := (h ((0:ℂ) • u)).fderiv.differentiableAt.hasFDerivAt.comp_hasDerivAt
    (0:ℂ) (ride u 0)
  have hd := (hh.clm_apply (hasDerivAt_const (0:ℂ) u)).deriv
  simpa only [curve,Function.comp_def,zero_smul,map_zero,add_zero] using congrArg (· / 2) hd

theorem ray_one (T : V → ℂ) (u : V) : ray T u 1 = T u := by simp [ray]
theorem ray_zero (T : V → ℂ) (u : V) : ray T u 0 = T 0 := by simp [ray]

theorem polar (T : V → ℂ) (x y : V) (z : ℂ) :
    curve T ((x+y)+z • (x-y)) - curve T ((x+y)-z • (x-y)) =
      4*z*(curve T x - curve T y) := by
  simp only [curve,map_add,map_sub,map_smul,_root_.add_apply,
    _root_.sub_apply,_root_.smul_apply,smul_eq_mul]
  ring

theorem curve_scale (T : V → ℂ) (u : V) (z : ℂ) :
    curve T (z • u) = z^2 * curve T u := by
  simp only [curve,map_smul,_root_.smul_apply,smul_eq_mul]; ring

theorem lin_scale (T : V → ℂ) (u : V) (z : ℂ) :
    lin T (z • u) = z * lin T u := map_smul _ _ _

end Test
end Plaquette
