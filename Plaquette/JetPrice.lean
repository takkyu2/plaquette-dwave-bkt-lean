module

public import Plaquette.VectorJet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Directional estimates in a dual norm, with different sizes for the dipole and its error. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Test
open Height

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable {x y : V} {T : V → ℂ} {M r b : ℝ}

theorem curve_price (h : Entire T) (hr : 0 < r) (hd : InDisk (ray T x) r⁻¹ M) :
    ‖curve T x‖ ≤ 4*M*r^2 := by rw [← h.second]; exact hd.second hr

theorem change_price (hr : 0 < r) (hd : InDisk (ray T x) r⁻¹ M) (he : ‖T x‖ ≤ M) :
    ‖T x - T 0‖ ≤ 2*M*r := by
  simpa only [ray_zero,ray_one] using hd.change hr (by rw [ray_one]; exact he)

theorem third_price (h : Entire T) (hr : 0 < r) (hd : InDisk (ray T x) r⁻¹ M)
    (he : ‖T x‖ ≤ M) : ‖T x - T 0 - lin T x - curve T x‖ ≤ 8*M*r^3 := by
  simpa only [ray_zero,ray_one,h.first,h.second] using hd.afterSecond hr
    (by rw [ray_one]; exact he)

theorem mixed_price (h : Entire T) (hr : 0 < r) (hb : 0 < b)
    (hp : InDisk (ray T ((x+y)+(b:ℂ) • (x-y))) r⁻¹ M)
    (hm : InDisk (ray T ((x+y)-(b:ℂ) • (x-y))) r⁻¹ M) :
    ‖curve T x - curve T y‖ ≤ 2*M*r^2/b := by
  have he := (norm_sub_le ..).trans (add_le_add (curve_price h hr hp) (curve_price h hr hm))
  rw [polar,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hb] at he
  norm_num at he
  rw [le_div_iff₀ hb]
  linarith

end Test
end Plaquette
