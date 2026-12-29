module

public import Plaquette.RoseRay
public import Plaquette.RoseMiddle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Sign of every pair of distinct equally coloured near currents. -/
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

def planes (a : Fin n) (d : ℕ) (U : S → Pair T) := fun s => layers a d (U s)

def piece (a : Fin n) (b : Cycle d) (r : T → T) (A : Pair T) (x y : Fin (d+1)) :=
  ray a b r A x false * ray a b r A y true - ray a b r A x true * ray a b r A y false

theorem piece_in (a : Fin n) (b : Cycle d) (r : T → T) (A : Pair T) (x y : Fin (d+1)) :
    Inside (routed a b r) (piece a b r A x y) :=
  .sub (.mul (panel_inside ..) (panel_inside ..)) (.mul (panel_inside ..) (panel_inside ..))

theorem neg_l {J : Type} (x y : Insert J) : (-x) * y = -(x*y) := by ext; simp

theorem neg_r {J : Type} (x y : Insert J) : x * (-y) = -(x*y) := by ext; simp

theorem neg_pair {J : Type} (x y : Insert J) : (-x) * (-y) = x*y := by
  rw [neg_l,neg_r,neg_neg]

theorem apart (W : ∀ b, Cut H l F r D a b) (hr : Function.Involutive r)
    (hu : ∀ s, Flip r (U s)) (hz : 0 < Z) (i j : Cycle d) (hn : i ≠ j) (he : common i j) :
    total (obs H l F Z) (near (planes a d U) i) (near (planes a d U) j) ≤ 0 := by
  obtain ⟨b,x,y,hx,hy,gx,gy⟩ := middle hn he
  have ha := Inside.sum _ (fun s => piece_in a b r (U s) x y)
  have hl (s : S) : piece a b r (U s) x y false = near (planes a d U) i s := by
    simp only [piece,Pi.sub_apply,Pi.mul_apply,ray_left,hx,hy]
    rw [neg_pair,neg_pair]; rfl
  have ht (s : S) : piece a b r (U s) x y true = near (planes a d U) j s := by
    simp only [piece,Pi.sub_apply,Pi.mul_apply,ray_right a b hr (hu s),gx,gy,
      Bool.false_eq_true,ite_false,ite_true]
    rw [neg_l,neg_r,neg_sub_neg,(act_comm _ _).eq]
    unfold near planes edge wedge
    rw [(act_comm (layers a d (U s) (j+1) false) _).eq]
  have hp := ha.positive (W b).frame l hz
  simp only [Finset.sum_apply,hl,ht] at hp
  exact neg_nonpos.mpr hp

end Rose
end Surface
end Plaquette
