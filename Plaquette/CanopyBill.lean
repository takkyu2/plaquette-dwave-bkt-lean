module

public import Plaquette.CanopyPin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A real charge and its checkerboard partner suffice for arbitrary complex phases. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Crystal
open Surface Mirror Tensor
namespace Canopy
set_option synthInstance.maxSize 4096

variable {n d : ℕ} {B : Type} [Fintype B]


variable {T : Type} [Fintype T] {c : Bool → T → ℂ} {e : Bool}
    {u : Grid n d → ℝ} {p P D h E : ℝ}

def Funded (u : Grid n d → ℝ) (h E : ℝ) :=
  ∃ f g, (∀ x, h + lap f x = u x) ∧ (∀ x, lap g x = paint x * u x) ∧
    dir f f ≤ E ∧ dir g g ≤ E

theorem Funded.fits (hu : Funded u h E) (hP : 0 ≤ P) (hp : 0 < p)
    (hh : volume n d * ((P * ∑ t, ‖c e t‖)*|h|) ≤ p/2)
    (he : 3 * price c D * E ≤ p^2/2) :
    Fits c P D p (beam c e u) := by
  obtain ⟨f,g,hf,hg,ha,hb⟩ := hu
  refine ⟨hp,fun z hz => ⟨pin e h z,lift e f g z,(value_lift c e u f g h z hf hg).symm,?_⟩⟩
  rw [mass_pin,energy_lift]
  have ht : volume n d * (|z.re| * ((P * ∑ t, ‖c e t‖)*|h|)) ≤ 1/2 := by
    rw [mul_left_comm]
    have hv := volume_pos n d
    refine (mul_le_mul (Complex.abs_re_le_norm _) hh (by positivity) (norm_nonneg _)).trans ?_
    rw [hz]
    field_simp; norm_num
  have hs : z.re^2 * dir f f + z.im^2 * dir g g ≤ ‖z‖^2 * E := by
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,add_mul,← sq,← sq]
    exact add_le_add (mul_le_mul_of_nonneg_left ha (sq_nonneg _))
      (mul_le_mul_of_nonneg_left hb (sq_nonneg _))
  have hd := mul_le_mul_of_nonneg_left hs
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) (price_nonneg c D))
  rw [hz,mul_left_comm (3*_) _ E] at hd
  have ha' : (p⁻¹)^2 * (3*price c D*E) ≤ 1/2 := by
    refine (mul_le_mul_of_nonneg_left he (sq_nonneg _)).trans ?_
    field_simp; norm_num
  linarith only [ht,hd,ha']

end Canopy
end Crystal
end Plaquette
