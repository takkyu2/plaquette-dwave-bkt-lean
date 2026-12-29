module

public import Plaquette.RoseColor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Real second and fourth moments from directional insertion bounds. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Surface
open Tensor
namespace Rose
set_option synthInstance.maxSize 4096

variable {I : Type} [Fintype I] [DecidableEq I]

variable {n d : ℕ} {T : Type} [Fintype T] [DecidableEq T] {r : T → T}
    {c : Bool → T → ℂ} {P D Z : ℝ}
open Crystal Canopy

variable {κ α : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ]
    {H : α → Sq κ} {l : List α} {F : Grid n d × T → Duo κ α}
    {A : Pair T} {a : Fin n} {Y w : ℝ}


variable {u v j k : Line (Grid n d × T)} {p q s m : ℝ}

theorem read_two (W : ∀ a b, Cut H l F r D a b) (hc : Twin r c)
    (hp : UniformBound H l F c P Z) (hu : Canopy.Fits c P D p (cx u)) (hv : Canopy.Fits c P D q (cx v)) :
    |obs H l F Z (act u * act v)| ≤ Real.exp 4 * p * q := by
  apply eval_two hp.part
  rw [mul_apply_eq_comp,act_cx,act_cx]
  exact (Canopy.two W hc hp hu hv).trans_eq (by ring)

theorem read_four (W : ∀ a b, Cut H l F r D a b) (hc : Twin r c)
    (hp : UniformBound H l F c P Z) (hu : Canopy.Fits c P D p (cx u)) (hv : Canopy.Fits c P D q (cx v))
    (hj : Canopy.Fits c P D s (cx j)) (hk : Canopy.Fits c P D m (cx k)) :
    |obs H l F Z (act u * act v * (act j * act k))| ≤ Real.exp 16 * p * q * s * m := by
  apply eval_two hp.part
  simp only [mul_apply_eq_comp,act_cx]
  exact (Canopy.four W hc hp hu hv hj hk).trans_eq (by ring)

end Rose
end Surface
end Plaquette
