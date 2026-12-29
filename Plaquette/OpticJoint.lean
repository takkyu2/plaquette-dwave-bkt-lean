module

public import Plaquette.OpticBinTimes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp

/-! Bounds on an integrated pair in separated bins and its replacement by left-edge marks. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open Matrix Tensor Plaquette.Lattice
open scoped Plaquette.Seven Matrix.Norms.L2Operator
namespace Optic
open Real
set_option synthInstance.maxSize 4096

open Time Filter Topology NormedSpace
open Surface (block scan scan_one scan_limit)
variable {κ : Type} [Fintype κ] [DecidableEq κ] {δ : ℝ}

variable [Nonempty κ] {m : ℕ} {H : Sq κ} {X Y : Sq κ} {i j : Fin m}

def timed (H : Sq κ) (δ : ℝ) (i j : Fin m) (X Y : Sq κ) :=
  frame H (before δ i) (finalTime δ j) (X * heat H (gapTime δ i j) * Y)

theorem timed_cost {x y : ℝ} (hp : 0 ≤ δ) (h : i < j)
    (hx : Estimate H δ x X) (hy : Estimate H δ y Y) :
    Estimate H (length m δ) (x*y) (timed H δ i j X Y) := by
  have he := ((Estimate.free H (before_nn hp i)).times
    ((hx.times (Estimate.free H (gap_nn hp h))).times hy)).times (Estimate.free H (final_nn hp j))
  rw [sum_gaps,mul_one,one_mul,mul_one] at he
  exact he

theorem marked (H : Sq κ) (X : Sq κ) (hp : 0 ≤ δ) {a : ℝ} (hx : ‖X‖ ≤ a) :
    Estimate H δ a (X * heat H δ) := by
  have hh := (Estimate.insert H hx).times (Estimate.free H hp)
  rwa [zero_add,mul_one] at hh

theorem timed_move (hp : 0 ≤ δ) (h : i < j) (hx : ‖X‖ ≤ 4) (hy : ‖Y‖ ≤ 4)
    (sx : Slip H X δ (1/10^109)) (sy : Slip H Y δ (1/10^109)) :
    Estimate H (length m δ) (1/10^108) (timed H δ i j (lone H δ X) (lone H δ Y) -
      frame H (before δ i) (after δ j) (X * heat H (sep δ i j) * Y)) := by
  have ha := timed_cost hp h (sx.cost hp) (lone_cost H Y hp hy)
  have hb := timed_cost hp h (marked H X hp hx) (sy.cost hp)
  have he := ha.plus hb
  have hv : timed H δ i j (X * heat H δ) (Y * heat H δ) =
      frame H (before δ i) (after δ j) (X * heat H (sep δ i j) * Y) := by
    rw [timed,frame,frame,Matrix.mul_assoc X,← heat_add,show δ+gapTime δ i j = sep δ i j by unfold gapTime;ring,
      ← Matrix.mul_assoc _ Y,← Matrix.mul_assoc (heat H (before δ i)) _ (heat H δ),
      Matrix.mul_assoc _ (heat H δ),← heat_add,show δ+finalTime δ j = after δ j by unfold finalTime;ring]
  rw [← hv]
  refine (Estimate.mono (a:=1/10^109*4 + 4*(1/10^109)) ?_ (by norm_num))
  convert he using 1
  simp only [timed,frame,Matrix.sub_mul,Matrix.mul_sub]
  abel

omit [Nonempty κ] in
theorem timed_split (H : Sq κ) (δ : ℝ) (i j : Fin m) (A : Bool → Sq κ) :
    doubleBin H A δ i j =
      timed H δ i j (lone H δ (A false)) (lone H δ (A true)) -
      timed H δ i j (lone H δ (A true)) (lone H δ (A false)) := by
  simp only [doubleBin,stripe,frame,two,timed,soaked,Matrix.mul_sub,Matrix.sub_mul]

theorem bin_cost (hp : 0 ≤ δ) (h : i < j) (A : Bool → Sq κ) (ha : ∀ b, ‖A b‖ ≤ 4) :
    Estimate H (length m δ) 32 (doubleBin H A δ i j) := by
  have he (b c) := timed_cost hp h (lone_cost H (A b) hp (ha b)) (lone_cost H (A c) hp (ha c))
  rw [timed_split]
  exact ((he ..).minus (he ..)).mono (by norm_num)

theorem bin_move (hp : 0 ≤ δ) (h : i < j) (A : Bool → Sq κ) (ha : ∀ b, ‖A b‖ ≤ 4)
    (sa : ∀ b, Slip H (A b) δ (1/10^109)) :
    Estimate H (length m δ) (1/10^107) (doubleBin H A δ i j - edgePair H A δ i j) := by
  have he (b c) := timed_move hp h (ha b) (ha c) (sa b) (sa c)
  have hh := (he false true).minus (he true false)
  rw [sub_sub_sub_comm] at hh
  rw [timed_split,edgePair,stripe,two,frame,Matrix.mul_sub,Matrix.sub_mul]
  exact hh.mono (by norm_num)

end Optic
end Mol
end Plaquette
