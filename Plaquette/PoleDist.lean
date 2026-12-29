module

public import Plaquette.PoleWalk
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Distance upper bound for the two-point energy and its exact reduction to a single voltage. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Height
open Tensor

variable {n : ℕ}

theorem short_legs (x : Site n) :
    |pole 0 x - pole (0:Site n) 0| ≤ 1344000*Real.log (1+(R x:ℝ)) := by
  obtain ⟨a,b⟩ := x
  have ha : |pole (0:Site n) (a,0) - pole (0:Site n) 0| ≤ 672000 * Real.log (1+(rad a:ℝ)) := by
    rcases short_repr a with h|h
    · simpa [step,nsmul_eq_mul,← h] using leg false (0:Site n) rfl (rad_size a)
    simpa [step,nsmul_eq_mul,← h] using back_leg false (0:Site n) rfl (rad_size a)
  have hb : |pole (0:Site n) (a,b) - pole 0 (a,0)| ≤ 672000 * Real.log (1+(rad b:ℝ)) := by
    rcases short_repr b with h|h
    · simpa [step,nsmul_eq_mul,← h] using leg true (a,0) rfl (rad_size b)
    simpa [step,nsmul_eq_mul,← h] using back_leg true (a,0) rfl (rad_size b)
  refine (abs_sub_le _ (pole 0 (a,0)) _).trans ((add_le_add hb ha).trans ?_)
  have h (u v : ℕ) (hu : u ≤ v) : Real.log (1+(u:ℝ)) ≤ Real.log (1+(v:ℝ)) :=
    Real.log_le_log (by positivity) (add_le_add_right (by exact_mod_cast hu) _)
  change _ ≤ 1344000*Real.log (1+((max (rad a) (rad b):ℕ):ℝ))
  linarith only [h _ _ (le_max_left (rad a) (rad b)),h _ _ (le_max_right (rad a) (rad b))]

def source (x y : Site n) := dot x - dot y
def voltage (x y : Site n) := inverseL n *ᵥ source x y
def resistance (x y : Site n) := source x y ⬝ᵥ voltage x y

theorem drop_at (x y : Site n) (f : Face n) :
    source x y ⬝ᵥ f = f x - f y := by rw [source,sub_dotProduct,dot_eq,dot_eq]

theorem source_mass (x y : Site n) : ∑ z, source x y z = 0 := by
  simpa [dotProduct] using drop_at x y (1:Face n)

theorem charge_solve (x y : Site n) : lap n *ᵥ voltage x y = source x y := by
  rw [voltage,green_solve,flat,average,source_mass,zero_div,zero_smul,sub_zero]

theorem resistance_eq (x y : Site n) : resistance x y = 2*(pole (0:Site n) 0 - pole 0 (x-y)) := by
  rw [resistance,drop_at,voltage,source,mulVec_sub,Pi.sub_apply,Pi.sub_apply]
  change pole x x - pole y x - (pole x y - pole y y) = _
  rw [reciprocal y x,relocate x x,relocate x y,relocate y y,sub_self,sub_self]
  ring

theorem resistance_upper (x y : Site n) :
    resistance x y ≤ 2688000*Real.log (1+(R (x-y):ℝ)) := by
  rw [resistance_eq]
  linarith [(abs_le.mp (short_legs (x-y))).1]

end Height
end Plaquette
