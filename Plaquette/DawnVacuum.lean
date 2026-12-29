module

public import Plaquette.DawnWidth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! The normalization by the empty current tends to the same Gaussian mass. -/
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

variable {δ : ℕ → ℝ}

theorem vacuum (hK : 0 < K) (hκ : Tendsto κ atTop (𝓝 K)) (hφ : Tendsto φ atTop atTop)
    (hd : Tendsto δ atTop (𝓝 0))
    (hb : ∀ i, Box G V β p M α t (δ (φ i)) (κ i) D (φ i)) :
    Tendsto (fun i => 1 / emptyW G none β (φ i) 0) atTop (𝓝 (theta K ^ 2)) := by
  have ht : Tendsto (fun i => theta (κ i) ^ 2) atTop (𝓝 (theta K ^ 2)) := by
    refine (mass_limit hK hκ hφ 0 0).congr (fun i => ?_)
    exact mass_self (by linarith only [(hb i).lower]) _
  have hl : Tendsto (leak p) atTop (𝓝 0) := by simpa using goes_away p 0
  have hh : Tendsto (fun n => deviation (5*δ n) (leak p n)) atTop (𝓝 0) := by
    simpa [deviation] using ((hd.const_mul 5).mul (hl.const_add 1)).add hl
  have hu := ((hh.comp hφ).mul ht).add ((total_zero p M 1).comp hφ)
  rw [zero_mul,add_zero] at hu
  have he : Tendsto (fun i => 1 / emptyW G none β (φ i) 0 - theta (κ i) ^ 2)
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    refine squeeze_zero (fun _ => abs_nonneg _) (fun i => ?_) hu
    exact (hb i).closed.plain (by linarith only [(hb i).lower])
      (closed_sum G none β (fun _ h => by cases h))
  simpa only [sub_add_cancel,zero_add] using he.add ht

end Alder
end Plaquette
