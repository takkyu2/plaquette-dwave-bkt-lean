module

public import Plaquette.RimeReflection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Pay for two differences by first removing the common diagonal. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Surface
open Tensor
namespace Rose
set_option synthInstance.maxSize 4096

open Crystal Canopy
variable {n d : ℕ} {T : Type} [DecidableEq T] [Fintype T] {r : T → T}
    {a : Fin n} {b : Cycle d} {A : Pair T}
variable {τ α : Type} [Fintype τ] [DecidableEq τ] [Nonempty τ]
    {H : α → Sq τ} {l : List α} {F : Grid n d × T → Duo τ α} {D Z : ℝ}
    {S : Type} [Fintype S] {U : S → Pair T}
open Mirror
open Flow (length length_pos)

variable {P Y B w : ℝ} {φ : Form (Grid n d × T)}
open Matrix Filter Topology
open Phase (sn cs size)
variable {V : Cut H l F r D a b}


variable (W : ∀ i k, Cut H l F r D i k) (hr : Function.Involutive r) (ha : Flip r A)
    (hp : UniformBound H l F (tint A) P Z) (hv : Size (tint A) P D n d Y w)
    (hn : 2 ≤ n) (a : Fin n)
include W hr ha hp hv hn

theorem quadratic (i j : Cycle d) (e : Bool) :
    |2*probe (obs H l F Z) (layers a d A) i i e -
     2*probe (obs H l F Z) (layers a d A) i j e| ≤ Real.exp 4 * Y^2 * (w*w) := by
  have hx : Priced (tint A) P D Y (layers a d A i - layers a d A j) w := by
    rw [diff_eq]
    exact fun b => real_ray _ _ _ (hv.small_fits (Canopy.far a hn i j))
  have he := point W ha.twin hp hx hx e e
  have hs := stationary (Z:=Z) (W a) hr ha e j i
  rw [Pi.sub_apply,map_sub,sub_mul,mul_sub,mul_sub,map_sub,map_sub,map_sub,
    (act_comm (layers a d A j e) (layers a d A i e)).eq] at he
  unfold probe at hs ⊢
  rw [abs_le] at he ⊢
  constructor <;> linarith only [he.1,he.2,hs]

theorem exchange (i j k m : Cycle d) (e : Bool) :
    probe (obs H l F Z) (layers a d A) i j e ≤
    probe (obs H l F Z) (layers a d A) k m e + Real.exp 4 * Y^2 * (w*w) := by
  have hs := stationary (Z:=Z) (W a) hr ha e k i
  have hx := (abs_le.mp (quadratic W hr ha hp hv hn a i j e)).1
  have hy := (abs_le.mp (quadratic W hr ha hp hv hn a k m e)).2
  linarith only [hx,hy,hs]

end Rose
end Surface
end Plaquette
