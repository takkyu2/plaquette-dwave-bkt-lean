module

public import Plaquette.DawnCurry
public import Plaquette.SlateSpace
public import Plaquette.WaveLift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! The Green correction vanishes in the ordered double limit. -/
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

open Height.Slate
variable {U W : ℕ → SpinWave.Point}

def far (U W : ℕ → SpinWave.Point) := Tendsto (fun i => radius (U i) (W i)) atTop atTop

def rest (u v : SpinWave.Point) (n : ℕ) :=
  Real.pi * resistance (place n u) (place n v) - Real.log (Slate.length u v) - Slate.constant

theorem far.apart (h : far U W) : ∀ᶠ i in atTop, U i ≠ W i := by
  filter_upwards [h.eventually (eventually_gt_atTop 0)] with i hi he
  simp [he,SpinWave.radius] at hi

theorem far.rest (h : far U W) (hφ : Tendsto φ atTop atTop) :
    Tendsto (fun i : ℕ × ℕ => Alder.rest (U i.1) (W i.1) (φ i.2)) grid (𝓝 0) := by
  let r (i : ℕ) := radius (U i) (W i)
  have hr : Tendsto (fun i => (r i:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp h
  have hm := iterated (f:=fun i j => 4096/(r i:ℝ) + 8192*(r i:ℝ)/side (φ j))
    (g:=fun i => 4096/(r i:ℝ)) (Eventually.of_forall (fun i => by
      simpa only [Function.comp_apply,add_zero] using ((grows.comp hφ).const_div_atTop
        (8192*(r i:ℝ))).const_add (4096/(r i:ℝ)))) (hr.const_div_atTop 4096)
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ hm
  apply eventually_curry_iff.mpr
  filter_upwards [h.eventually (eventually_ge_atTop 16)] with i hi
  filter_upwards [hφ.eventually (eventually_ge_atTop (2*r i))] with j hj
  exact Slate.energy _ _ _ hi (hj.trans (Nat.le_add_right _ _))

end Alder
end Plaquette
