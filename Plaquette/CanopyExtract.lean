module

public import Plaquette.CanopyQuota
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Two- and four-point bounds without any independence assumption. -/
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
variable {u v w t : Grid n d × T → ℂ} {p q s m : ℝ}

omit [DecidableEq T] in
theorem Fits.neg (hu : Fits c P D p u) {x : ℂ} (hx : ‖x‖ = p⁻¹) :
    Quota c P D 1 (-(x • u)) := by
  rw [← neg_smul]
  exact hu.2 _ ((norm_neg _).trans hx)

theorem two (W : ∀ a b, Cut H l F r D a b) (hc : Twin r c) (hp : UniformBound H l F c P Z)
    (hu : Fits c P D p u) (hv : Fits c P D q v) :
    ‖act u (act v (data H l F)) ∅‖ ≤ Real.exp 4 * Z * q * p := by
  refine second hu.1 hv.1 (fun x y hx hy => Quota.bound W hc hp ?_)
  rw [neg_add]
  convert (hu.neg hx).join (hv.neg hy) hp.cost using 1
  norm_num

theorem four (W : ∀ a b, Cut H l F r D a b) (hc : Twin r c) (hp : UniformBound H l F c P Z)
    (hu : Fits c P D p u) (hv : Fits c P D q v) (hw : Fits c P D s w)
    (ht : Fits c P D m t) :
    ‖act u (act v (act w (act t (data H l F)))) ∅‖ ≤ Real.exp 16 * Z * m * s * q * p := by
  refine fourth hu.1 hv.1 hw.1 ht.1 (fun x y z a hx hy hz ha => Quota.bound W hc hp ?_)
  rw [add_assoc (x • u + y • v),neg_add,neg_add,neg_add (z • w)]
  convert ((hu.neg hx).join (hv.neg hy) hp.cost).join
    ((hw.neg hz).join (ht.neg ha) hp.cost) hp.cost using 1
  norm_num

end Canopy
end Crystal
end Plaquette
