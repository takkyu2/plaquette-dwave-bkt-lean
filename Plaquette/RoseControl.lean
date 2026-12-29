module

public import Plaquette.RoseWedge
public import Plaquette.RosePrice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Two real charges give the determinant bound on a block. -/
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


def Priced (c : Bool → T → ℂ) (P D Y : ℝ) (x : Pair (Grid n d × T)) (p : ℝ) :=
  ∀ b, Canopy.Fits c P D (Y*p) (cx (x b))

variable {x y u v : Pair (Grid n d × T)} {p q s m : ℝ}

theorem point (W : ∀ a b, Cut H l F r D a b) (hc : Twin r c)
    (hp : UniformBound H l F c P Z) (hu : Priced c P D Y u p) (hv : Priced c P D Y v q)
    (b e : Bool) :
    |obs H l F Z (act (u b) * act (v e))| ≤ Real.exp 4 * Y^2 * (p*q) :=
  (read_two W hc hp (hu b) (hv e)).trans_eq (by ring)

theorem paired (W : ∀ a b, Cut H l F r D a b) (hc : Twin r c)
    (hp : UniformBound H l F c P Z) (hu : Priced c P D Y u p) (hv : Priced c P D Y v q)
    (hx : Priced c P D Y x s) (hy : Priced c P D Y y m) :
    |obs H l F Z (wedge u v * wedge x y)| ≤
      4 * Real.exp 16 * Y^4 * (p*q) * (s*m) := by
  have hh (i j k t : Bool) := read_four W hc hp (hu i) (hv j) (hx k) (hy t)
  simp only [wedge,sub_mul,mul_sub,map_sub]
  refine (abs_sub _ _).trans (le_trans
    (add_le_add ((abs_sub _ _).trans (add_le_add (hh ..) (hh ..)))
      ((abs_sub _ _).trans (add_le_add (hh ..) (hh ..)))) ?_)
  exact le_of_eq (by ring)

end Rose
end Surface
end Plaquette
