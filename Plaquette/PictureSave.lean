module

public import Plaquette.PictureOffer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Preservation of the entire new remainder under a symmetry. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Coarse
open scoped Classical
open Polymer Test
open Height hiding flat

variable {n j k d : ℕ} {X Y : Label n} {o x y : Site n} {P Q : Packet n}
    {F : Batch n} {i l : Bool} {t : ℝ}


namespace Picture
variable (e : Picture n)

theorem tail (k : ℕ) (t : ℝ) (hc : e.Carries j F) (ha : 1000*spanR j < side n)
    (hp : Supported j F) (X : Label n) :
    (basic j k F t).tail j k (e.label X) = e.send ((basic j k F t).tail j k X) := by
  apply e.error
  · rintro ⟨Y,_|o⟩ hy
    · exact e.source k t hc Y (mem_slots.mp hy)
    exact (map_zero e.send).symm
  · rintro ⟨Y,_|o⟩ hy
    · exact e.left k t hc ha hp Y (mem_slots.mp hy)
    exact e.give k t hc ha hp (mem_slots.mp hy) o
  rintro ⟨Y,_|o⟩ hy
  · exact e.cash k t hc (mem_slots.mp hy)
  exact (map_zero e.value).symm

theorem remainder (k : ℕ) (t : ℝ) (hc : e.Carries j F) (ha : 1000*spanR j < side n)
    (hp : Supported j F) : e.Carries k (Coarse.remainder j k F t) := by
  intro X _
  simp only [Coarse.remainder,Pi.add_apply,e.tail k t hc ha hp,map_add]
  congr 1
  by_cases hx : X ∈ labels n j
  · simpa only [restrictTo,e.label_iff,hx,ite_true] using e.left k t hc ha hp X hx
  simp only [restrictTo,e.label_iff,hx,ite_false,map_zero]

end Picture

end Coarse
end Plaquette
