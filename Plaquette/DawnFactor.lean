module

public import Plaquette.DawnLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Positive rank-one amplitude in the physical electron-pair channels. -/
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

variable {A : ArrayOf Z} {a : Z → Z → ℝ}

theorem Singular.minor (h : Singular K A) (ht : ∀ i j, Leads K (A i j) (a i j)) (i j : Z) :
    a i i * a j j - a i j * a j i = 0 := by
  let r (b : Bool) := if b then j else i
  have hh := h (fun _ => axis) (fun _ _ => 0) r r
    (fun u v => a (r u) (r v)) (fun _ _ => along_axis)
    (fun u v => ht (r u) (r v) _ _ along_axis)
  exact hh

theorem Samples.symmetric (hs : Samples G V β A) (he : EvenPairs A)
    (ht : ∀ i j, Leads K (A i j) (a i j)) (i j : Z) :
    a i j = a j i := by
  refine tendsto_nhds_unique_of_eventuallyEq (ht i j _ _ along_axis)
    (ht j i _ _ along_axis) ?_
  filter_upwards [along_axis.apart] with k hk
  have hh : Match (axis k) 0 0 (axis k) := Or.inr (by simp)
  exact congrArg (scale K (axis k) 0 * ·)
    ((hs.transpose hk).trans (he j i _ _ _ _ hk hh).symm)

def PositiveFactors (K : ℝ) (A : ArrayOf Z) :=
  ∃ b : Z → ℝ, (∀ i, 0 < b i) ∧ ∀ i j, Leads K (A i j) (b i * b j)

theorem Boxes.factors (h : Alder.Boxes G V β p M α) (hK : 0 < K) (hβ : 0 < β)
    (hr : Reads G β K) (hs : Samples G V β A)
    (hf : Frames G V β) (hw : ∀ i j, FormOf K (A i j)) : PositiveFactors K A := by
  have hm := h.singular hK hβ hr hs
  have he := hs.even hf
  choose a ha ht using fun i j => hm.limit he hK (hw i j)
  refine ⟨fun i => Real.sqrt (a i i),fun i => Real.sqrt_pos.mpr (ha i i),?_⟩
  intro i j
  have hl := hm.minor ht i j
  rw [hs.symmetric he ht j i,← sq] at hl
  rw [← Real.sqrt_mul (ha i i).le,sub_eq_zero.mp hl,Real.sqrt_sq (ha i j).le]
  exact ht i j

end Alder
end Plaquette
