module

public import Plaquette.CanopyExtract
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Embedding one complex direction into the four potentials. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Crystal
open Surface Mirror Tensor
namespace Canopy
set_option synthInstance.maxSize 4096

variable {n d : ℕ} {B : Type} [Fintype B]


variable {T : Type} [Fintype T] (c : Bool → T → ℂ) (e : Bool)
    (u f g : Grid n d → ℝ) (h : ℝ) (z : ℂ)

def beam (x : Grid n d × T) : ℂ := c e x.2 * (u x.1 : ℂ)
def pin (i : Part) : ℝ := if i.1 = e then if i.2 then 0 else z.re * h else 0
def lift (i : Part) : Grid n d → ℝ :=
  if i.1 = e then if i.2 then z.im • g else z.re • f else 0

theorem mass_pin (P : ℝ) :
    mass c P (pin e h z) = |z.re| * ((P * ∑ t, ‖c e t‖) * |h|) := by
  cases e <;> simp [mass,Part,Fintype.sum_prod_type,pin,abs_mul] <;> ring

theorem energy_lift :
    energy (lift e f g z) = z.re^2 * dir f f + z.im^2 * dir g g := by
  have he : dir (0 : Grid n d → ℝ) 0 = 0 := by simp [dir,bondAt]
  cases e <;> simp [energy,Part,Fintype.sum_prod_type,lift,he,scale_dir,
    add_comm]

omit [Fintype T] in
theorem value_lift (hf : ∀ x, h + lap f x = u x) (hg : ∀ x, lap g x = paint x * u x) :
    value (pin e h z) (lift e f g z) c = z • beam c e u := by
  funext ⟨x,t⟩
  have hh : lap (0 : Grid n d → ℝ) x = 0 := by simp [lap,dir,bondAt]
  have hp : (paint x : ℂ) * (paint x : ℂ) = 1 := by
    rw [← Complex.ofReal_mul,show paint x * paint x = 1 from symbol_sq n x,Complex.ofReal_one]
  have hq : z = (z.re:ℂ) + (z.im:ℂ) * Complex.I := (Complex.re_add_im _).symm
  have aux (r : ℂ) :
      r * ↑(z.re * h + z.re * lap f x) +
      r * (↑(paint x) * Complex.I) * ↑(z.im * (paint x * u x)) = z * (r * ↑(u x)) := by
    rw [← mul_add,hf]
    push_cast
    linear_combination -r * ↑(u x) * hq + r * (z.im:ℂ) * Complex.I * ↑(u x) * hp
  have haux := aux (c e t)
  cases e <;> simp [value,Part,Fintype.sum_prod_type,lift,pin,mask,hh,lap_real,
    hg,beam] <;> simpa [add_comm] using haux

end Canopy
end Crystal
end Plaquette
