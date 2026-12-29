module

public import Plaquette.DawnTests
public import Mathlib.Order.Filter.Curry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Take the infinite-volume limit first. The subsequent distance limit has its own index. -/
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

abbrev grid : Filter (ℕ × ℕ) := (atTop : Filter ℕ).curry atTop

theorem along_first : Tendsto (fun i : ℕ × ℕ => i.1) grid atTop := by
  intro S hS
  exact eventually_curry_iff.mpr ((show ∀ᶠ i : ℕ in atTop, i ∈ S from hS).mono
    fun i hi => Eventually.of_forall fun _ => hi)

theorem along_second : Tendsto (fun i : ℕ × ℕ => i.2) grid atTop := by
  intro S hS
  exact eventually_curry_iff.mpr (Eventually.of_forall fun _ => hS)

theorem along_grid {f : ℕ → ℕ → ℝ} {a : ℝ}
    (h : ∀ᶠ i in atTop, Tendsto (f i) atTop (𝓝 a)) :
    Tendsto (fun i : ℕ × ℕ => f i.1 i.2) grid (𝓝 a) :=
  Tendsto.curry (f:=f) h

theorem iterated {f : ℕ → ℕ → ℝ} {g : ℕ → ℝ} {a : ℝ}
    (hf : ∀ᶠ i in atTop, Tendsto (f i) atTop (𝓝 (g i)))
    (hg : Tendsto g atTop (𝓝 a)) :
    Tendsto (fun i : ℕ × ℕ => f i.1 i.2) grid (𝓝 a) := by
  have hh : Tendsto (fun i : ℕ × ℕ => f i.1 i.2 - g i.1) grid (𝓝 0) := by
    refine along_grid (f:=fun j k => f j k - g j) (hf.mono fun j hj => ?_)
    simpa only [sub_self] using hj.sub_const (g j)
  simpa only [Function.comp_def,sub_add_cancel,zero_add] using hh.add (hg.comp along_first)

end Alder
end Plaquette
