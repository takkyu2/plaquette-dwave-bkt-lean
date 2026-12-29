module

public import Plaquette.WaveSpec
public import Plaquette.GrowMoment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Limits of the torus charts at fixed signed lattice points. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Alder
open scoped Classical
open Filter Topology Harmonic Horizon PairLimit Flux
variable {O I B Z : Type} [Fintype O] [DecidableEq O] [Fintype I] [Fintype B]
    {n D : ℕ} {K M p α t E β : ℝ} {x y : Site n} {i j : Z}
    {G : Cell O I B} {V : Z → Fin 4 → O}

open SpinWave Height
set_option synthInstance.maxSize 4096
variable {u v : SpinWave.Point} {κ : ℕ → ℝ} {φ : ℕ → ℕ}

theorem grows : Tendsto (fun n => (side n : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 4)

def turn (z : ℤ) : ℤ := if z < 0 then 1 else 0

theorem chart_scalar (z : ℤ) :
    Tendsto (fun n => (((z : Coord n).val:ℝ) / (side n:ℝ))) atTop (𝓝 (turn z:ℝ)) := by
  cases z with
  | ofNat j =>
    simp only [turn,Int.ofNat_eq_natCast,Int.natCast_nonneg,not_lt.mpr,ite_false,
      Int.cast_zero,Int.cast_natCast]
    refine (grows.const_div_atTop j).congr' ?_
    filter_upwards [eventually_ge_atTop j] with n hn
    rw [ZMod.val_natCast_of_lt (show j < side n by unfold side; omega)]
  | negSucc j =>
    have ha := tendsto_const_nhds (x:=(1:ℝ)) |>.sub (grows.const_div_atTop ((j+1:ℕ):ℝ))
    rw [sub_zero] at ha
    rw [turn,ite_eq_left (by omega), Int.cast_one]
    refine ha.congr' ?_
    filter_upwards [eventually_ge_atTop j] with n hn
    have hj : j+1 < side n := by unfold side; omega
    have hi : NeZero (((j+1:ℕ):Coord n)) := by
      constructor
      intro h
      have hg := ZMod.val_natCast_of_lt hj
      rw [h,ZMod.val_zero] at hg
      omega
    rw [Int.cast_negSucc, ZMod.val_neg_of_ne_zero, ZMod.val_natCast_of_lt hj,
      Nat.cast_sub hj.le,sub_div,div_self (Flux.side_pos n).ne']

def turns (u : SpinWave.Point) : Winding := fun i => turn (if i then u.2 else u.1)

theorem chart_limit (u : SpinWave.Point) (i : Bool) :
    Tendsto (fun n => Flux.chart i (place n u)) atTop (𝓝 (turns u i:ℝ)) := by
  cases i
  · exact chart_scalar u.1
  exact chart_scalar u.2

theorem drift_limit (u v : SpinWave.Point) (w : Winding) (i : Bool) :
    Tendsto (fun n => Height.drift (place n u) (place n v) w i) atTop
      (𝓝 (((w+(turns v-turns u)) i):ℝ)) := by
  simp only [Pi.add_apply,Pi.sub_apply,Int.cast_add,Int.cast_sub]
  exact ((chart_limit v i).sub (chart_limit u i)).const_add _

end Alder
end Plaquette
