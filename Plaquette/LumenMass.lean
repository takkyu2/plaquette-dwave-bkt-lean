module

public import Plaquette.LumenMove
public import Plaquette.PeakThermal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Integer shifts of the seam charts cancel in the displaced Gaussian sum. -/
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

def laps (u x : Site n) (i : Bool) : ℤ :=
  (((coord i u).val + (coord i x).val) / side n : ℕ)

theorem chart_add (i : Bool) (u x : Site n) :
    chart i (u+x) = chart i u + chart i x - laps u x i := by
  have h := Nat.mod_add_div ((coord i u).val + (coord i x).val) (side n)
  have he := congrArg (fun a : ℕ => (a:ℝ)) h
  simp only [Nat.cast_add,Nat.cast_mul] at he
  rw [Flux.chart,Flux.chart,Flux.chart,coord_add,ZMod.val_add,laps,Int.cast_natCast]
  have hp := Flux.side_pos n
  field_simp
  simp only [side,Nat.cast_add] at he ⊢
  linarith

theorem mass_add (u x y : Site n) :
    Horizon.mass K (u+x) (u+y) = Horizon.mass K x y := by
  simp only [Horizon.mass,profile,all_pairs]
  rw [← (Equiv.addRight (laps u x-laps u y)).tsum_eq (wind K x y)]
  apply tsum_congr
  intro w
  have he (i : Bool) : Height.drift (u+x) (u+y) w i =
      Height.drift x y (w+(laps u x-laps u y)) i := by
    simp only [Height.drift,Pi.add_apply,Pi.sub_apply,Int.cast_add,Int.cast_sub,chart_add]
    ring
  simp only [wind,he,Equiv.coe_addRight]

theorem mass_swap (x y : Site n) : Horizon.mass K y x = Horizon.mass K x y := by
  simp only [Horizon.mass,profile,all_pairs]
  rw [← (Equiv.neg Winding).tsum_eq (wind K x y)]
  apply tsum_congr
  intro w
  have he (i : Bool) : Height.drift x y (-w) i = -Height.drift y x w i := by
    simp only [Height.drift,Pi.neg_apply,Int.cast_neg]
    ring
  simp only [wind,Equiv.neg_apply,he,neg_sq]

theorem value_add (u x y : Site n) :
    value G V β K (u+x) (u+y) i j = value G V β K x y i j := by
  rw [value,value,trace_move,Alder.weight,Alder.weight,mass_add,Horizon.gain,Horizon.gain,
    resistance_eq,resistance_eq,add_sub_add_left_eq_sub]

theorem value_swap (x y : Site n) :
    value G V β K y x j i = value G V β K x y i j := by
  have ht : corr G none β (V j) (V i) y x = corr G none β (V i) (V j) x y :=
    PairScale.thermal_pair β (H_symm G n) _ _ _
  rw [value,value,ht,Alder.weight,Alder.weight,mass_swap,Horizon.gain,Horizon.gain,resistance_eq,
    resistance_eq,← relocate y x,← relocate x y,reciprocal y x]

end Lumen
end Plaquette
