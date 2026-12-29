module

public import Plaquette.LumenMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Compare an arbitrary separation and a reference vector in the same periodic box. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Lumen
open scoped Classical
open Filter Topology Harmonic Horizon PairLimit Flux
variable {O I B Z : Type} [Fintype O] [DecidableEq O] [Fintype I] [Fintype B]
    {n D : ℕ} {K M p α t E β : ℝ} {x y : Site n} {i j : Z}
    {G : Cell O I B} {V : Z → Fin 4 → O}

open SpinWave Height Alder
set_option synthInstance.maxSize 4096

theorem rectangle (h : Test G V β α t K D n) (hd : D < R (x-y)) {z : Site n}
    (hz : D < R z) (i j : Z) :
    |value G V β K x y i j ^ 2 - value G V β K z 0 i i * value G V β K z 0 j j| ≤
      41*α^2*t := by
  let X (a : Bool) := if a then y+z else x
  let Y (a : Bool) := if a then x+z else y
  let f (a : Bool) := if a then j else i
  let g (a : Bool) := if a then i else j
  have hh : Coarse.Canopy.distant D X Y := by
    intro a b
    cases a <;> cases b
    · exact hd
    · simpa only [X,Y,ite_true,Bool.false_eq_true,ite_false,sub_add_eq_sub_sub,sub_self,zero_sub,R_neg] using hz
    · simpa [X,Y] using hz
    simpa only [X,Y,ite_true,add_sub_add_right_eq_sub,← neg_sub x y,R_neg] using hd
  have hr (u : Site n) (r : Z) : value G V β K (u+z) u r r = value G V β K z 0 r r := by
    simpa only [add_zero] using (value_add (G:=G) (V:=V) (β:=β) (K:=K) (i:=r) (j:=r) u z 0)
  have e := h X Y f g hh
  simp only [det,X,Y,f,g,Bool.false_eq_true,ite_false,ite_true] at e
  rw [value_swap (x+z) x,hr x,hr y,add_comm y z,add_comm x z,value_add,value_swap x y,← sq] at e
  exact e

end Lumen
end Plaquette
