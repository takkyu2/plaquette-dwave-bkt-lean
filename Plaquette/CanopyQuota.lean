module

public import Plaquette.CanopyAdd
public import Plaquette.HedgeCauchy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A common domain for the two and four directional derivatives. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Crystal
open Surface Mirror Tensor
namespace Canopy
set_option synthInstance.maxSize 4096

variable {n d : ℕ} {B : Type} [Fintype B]

variable {T : Type} [Fintype T] [DecidableEq T] {r : T → T} {c : Bool → T → ℂ}
variable {τ α : Type} [Fintype τ] [DecidableEq τ] [Nonempty τ]
    {H : α → Sq τ} {l : List α} {F : Grid n d × T → Duo τ α}
    {P D Z : ℝ}


open Surface.Hedge

def data (H : α → Sq τ) (l : List α) {I : Type} [Fintype I] [DecidableEq I]
    (F : I → Duo τ α) : Book I := fun s => (Grove.moment H l F s : ℂ)

def Quota (c : Bool → T → ℂ) (P D A : ℝ) (u : Grid n d × T → ℂ) :=
  ∃ (v : Part → ℝ) (f : Field Part n d), u = value v f c ∧
    volume n d * mass c P v + 3 * price c D * energy f ≤ A

def Fits (c : Bool → T → ℂ) (P D p : ℝ) (u : Grid n d × T → ℂ) :=
  0 < p ∧ ∀ z : ℂ, ‖z‖ = p⁻¹ → Quota c P D 1 (z • u)

omit [DecidableEq T] in
theorem Quota.join {u w : Grid n d × T → ℂ} {A B : ℝ}
    (hu : Quota c P D A u) (hw : Quota c P D B w) (hP : 0 ≤ P) :
    Quota c P D (2*(A+B)) (u+w) := by
  obtain ⟨v,f,rfl,hv⟩ := hu
  obtain ⟨z,g,rfl,hz⟩ := hw
  refine ⟨v+z,f+g,(add_value _ _ _ _ _).symm,?_⟩
  have ht := mul_le_mul_of_nonneg_left (mass_add c hP v z) (volume_pos n d).le
  have he := mul_le_mul_of_nonneg_left (energy_add f g)
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) (price_nonneg c D))
  linarith only [ht,he,hv,hz]

theorem Quota.bound (W : ∀ a b, Cut H l F r D a b) (hc : Twin r c)
    (hp : UniformBound H l F c P Z) {u : Grid n d × T → ℂ} {A : ℝ}
    (hu : Quota c P D A (-u)) : ‖poly (data H l F) u‖ ≤ Real.exp A * Z := by
  obtain ⟨v,f,he,hb⟩ := hu
  have hh := global_bound W hc hp v f
  rw [← he,Grove.series,neg_neg] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hb) hp.part.le)

end Canopy
end Crystal
end Plaquette
