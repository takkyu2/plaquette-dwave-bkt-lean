module

public import Plaquette.CanopyBulk
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! An all-orders Gaussian bound for arbitrary complex fields. -/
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
    {D : ℝ} {a : Fin n} {b : Cycle d}


structure UniformBound (H : α → Sq τ) (l : List α) (F : Grid n d × T → Duo τ α)
    (c : Bool → T → ℂ) (P Z : ℝ) : Prop where
  cost : 0 ≤ P
  part : 0 < Z
  bound : ∀ v z : Part → ℝ, ‖Grove.series H l F (value v (fun i _ => z i) c)‖ ≤
      Real.exp (volume n d * mass c P v) * Z

omit [Nonempty τ] in
theorem Absolute.uniform {P Z : ℝ} (hp : Absolute H l F P Z)
    (c : Bool → T → ℂ) : UniformBound H l F c P Z where
  cost := hp.cost
  part := hp.part
  bound v z := (hp.raw _).trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (base v z c hp.cost)) hp.part.le)

theorem global_bound (W : ∀ a b, Cut H l F r D a b) (hc : Twin r c)
    {P Z : ℝ} (hp : UniformBound H l F c P Z) (v : Part → ℝ) (f : Field Part n d) :
    ‖Grove.series H l F (value v f c)‖ ≤
      Real.exp (volume n d * mass c P v + 3 * price c D * energy f) * Z := by
  have hb := hp.bound v
  rw [Real.exp_add,mul_right_comm]
  exact dominate (fun u => Grove.series H l F (value v u c)) hb
    (fun u a b => (W a b).reflect hc v u) f

end Canopy
end Crystal
end Plaquette
